[简体中文](README.md) · **English**

# [ReceptorCore — Joint Learning of States, Parameters, and Computational Structure](theory/RC-joint-learning-EN.pdf)

**Main paper in English** · Translation of the December 31, 2026 revision · 64 pages

**[Read the English paper](theory/RC-joint-learning-EN.pdf)** · **[Download the English PDF](https://github.com/xiongbaozhao-gif/ReceptorCore/raw/refs/heads/main/theory/RC-joint-learning-EN.pdf)**

Suppose the only feedback a recurrent network gets for each input sequence is the correct final answer. How can it learn what to remember at each step? Can the same computation account for several sequences? When their requirements conflict, should the network try a different internal trajectory, change a weight, or add a connection or a node?

**ReceptorCore (RC) learns internal state trajectories, shared parameters, and computational structure together.** A correct answer narrows the set of possible internal states at readout time. RC searches for reachable trajectories within those constraints, solves for parameters that can produce them across time steps and examples, and uses feasibility tests to decide when to change the structure.

<p align="center">
  <img src="theory/figures/target-trajectories-en.svg" width="570" alt="Three trajectories start in the same state and enter the same Gaussian target region along different paths.">
  <br>
  <em>Adapted from Figure 4. Several trajectories can yield the same answer. Which of them can the network actually produce?</em>
</p>

The introduction on p. 3 starts with a thought experiment. If we replaced neurons one by one with silicon components, which computational relationships would we have to preserve for the system to behave the same way after the same experiences? Algorithm 1 on p. 31 describes the learning procedure. The theoretical results begin on p. 33 and the experiments on p. 55.

## How RC computes

### How information enters the network

Each node stores a continuous state between −1 and 1. The vector $H_t$ collects the node states at tick *t*. One **tick** is a synchronous update of the entire network. Equation (2.1) defines the update.

```math
H_{t+1}=\mathrm{clip}\left(W H_t+P_E(H_t)u_t\right)
```

- **Internal propagation.** The matrix $W$ describes the directed connections. Each node reads the state from the preceding tick, so a signal takes two ticks to traverse two consecutive edges.
- **Input.** The current input $u_t$ enters the network through the matrix $P_E(H_t)$. This matrix depends on the internal state, so the same input can have different effects depending on what came before.
- **State update.** The function $\mathrm{clip}$ clips each coordinate to $[-1,1]$. During continuous operation, the network carries its current state into the next example.

### How several nodes produce one output

RC uses a **joint Gaussian readout across nodes and time**. A firing group can combine states from different ticks. In the example on p. 9, it reads node 2 from two ticks ago, node 5 from the preceding tick, and nodes 8 and 12 from the current tick. These coordinates form a vector $z_c$. Its squared Mahalanobis distance from the group center $\mu_c$ is

```math
q_c=(z_c-\mu_c)^\top\Sigma_c^{-1}(z_c-\mu_c)
```

The positive definite matrix $\Sigma_c$ determines how sensitive the group is to deviations in different directions. Its Gaussian activation is $a_c=\exp(-q_c/2)$. A group qualifies to fire when $q_c\leq\rho_c$. Under the single-symbol protocol, the qualifying group with the highest score $s_c=\kappa_c-q_c/2$ wins. If none qualifies, the network stays silent. A dedicated group emits the stop symbol.

For learning, RC uses this rule in reverse. For a desired symbol, RC can choose a group that emits it and require that group to enter its firing region and outscore its competitors by a chosen margin. Intermediate states that receive no direct supervision can still vary.

## Working backward from an answer

Equation (2.4) combines the initial state, the recurrence at every tick, and the required behavior of each example into one set of constraints. Among feasible candidates, RC weighs the cost of structural changes, the size of parameter updates, and how well different examples agree on a shared computation.

### 1. Search for target state trajectories

A trajectory might satisfy every readout condition yet be unreachable from the actual initial state under a single set of parameters. RC treats the target trajectory $H$ as a variable and checks both the output requirements and the network dynamics.

Changing a weight affects the next tick directly. That change then propagates through later states. Accumulating these effects over time gives a local estimate of which directions are reachable and how large a parameter change each direction requires. A state closer to the firing center can cost more to reach. Pages 20–23 derive this measure and state when it applies.

### 2. Solve for shared parameters across ticks

A connection uses the same weight at every tick. The example on p. 19 shows why the constraints on a single weight $w$ must be solved together.

| First tick | Second tick | Can one weight satisfy both? |
| --- | --- | --- |
| $0.4w=0.2$ | $0.8w=0.4$ | Yes. Both give $w=0.5$. |
| $0.4w=0.2$ | $0.8w=0.6$ | No. The first requires $w=0.5$ and the second requires $w=0.75$. |

Once the preceding states and inputs are fixed, a target strictly inside the clipping interval gives an equality. A target of 1 requires the value before clipping to be at least 1. A target of −1 requires it to be at most −1. Theorem 4.1 gives a necessary and sufficient condition for realizing a fixed trajectory exactly. The same parameters must satisfy all these constraints across ticks and examples.

### 3. Decide whether a conflict calls for a structural change

The second row has no solution for the specified targets. Suppose the second target can instead be anywhere in the closed interval $[0.4,0.6]$. Then $w=0.5$ satisfies both ticks. **A different choice of target can resolve a conflict without changing the network.**

Other conflicts require the network to retain more information. Suppose two histories lead to the same complete operating state, including the history window used by the readout and the current input phase. Given identical future inputs, a deterministic system will respond identically. If the task requires different answers, the network must preserve the distinction before it disappears and provide a way to use it later.

When both targets and parameters are unknown, RC can first relax the constraints so the relaxed system contains every admissible candidate in the domain under study. If even this system is infeasible, the whole domain can be ruled out. For linear constraints $Ax\leq b$, a vector satisfying the following conditions is a certificate of infeasibility.

```math
\lambda\geq 0,\qquad A^\top\lambda=0,\qquad b^\top\lambda \lt 0
```

If a solution existed, weighting the rows by $\lambda$ and adding them would give the contradiction $0\leq b^\top\lambda \lt 0$. The nonzero coefficients identify a set of conflicting requirements. Tracing them back to ticks, nodes, and connections helps narrow the choices for rewiring, adding nodes, or changing firing groups. Each proposed change still needs testing. If the search budget runs out with neither a solution nor a certificate covering the relevant domain, the result remains **undetermined**.

### 4. Validate the candidate under the actual dynamics

The solver explores candidate trajectories in a working copy. It includes the behaviors to preserve alongside the new requirements. Before accepting an update, RC reruns the original recurrence with the proposed parameters and structure. It checks that old and new requirements hold together and that computation can continue from the current state. Once the update passes, existing nodes retain their live states and new nodes receive their prescribed initial values.

<p align="center">
  <img src="theory/figures/learning-cycle-en.svg" width="680" alt="Behavioral feedback constrains the target search. RC solves across ticks and validates the update. A certificate of infeasibility can guide structural changes and another solve.">
  <br>
  <em>Adapted from Figure 16. The learning cycle uses behavioral feedback while the network continues to run.</em>
</p>

## How examples become reusable rules

On p. 44, the learner sees strings made of <code>a</code> and <code>b</code>. It receives just five final answers.

| Input | Empty string | `a` | `aa` | `b` | `ab` |
| --- | ---: | ---: | ---: | ---: | ---: |
| Answer | 0 | 1 | 0 | 0 | 1 |

Two distinct answers require at least two behaviorally distinct states. In the smallest consistent deterministic model, the empty string identifies the starting state. The answers for `a` and `aa` show that `a` switches states in both directions. The answers for `b` and `ab` establish a self-loop at each state. On the unseen string `baaba`, the model follows 0 → 0 → 1 → 0 → 0 → 1 and answers 1.

<p align="center">
  <img src="theory/figures/parity-en.svg" width="540" alt="The machine starts in state 0. Reading a switches between 0 and 1. Reading b leaves the state unchanged.">
  <br>
  <em>Adapted from Figure 21. Two states suffice to track whether the number of occurrences of <code>a</code> is even or odd.</em>
</p>

If the task is to decide whether the number of occurrences of <code>a</code> is odd, these transitions work for strings of any length. With more states, other rules could fit the same five answers. Two histories can safely share a state if they lead to the same behavior for every valid continuation. Merging them just because their current answers match can discard information needed later.

## Theoretical results and their assumptions

What can a network compute? When can it learn that computation from final answers alone? Chapter 4 gives separate conditions for representation, learning, and generalization.

| Question | Result and scope |
| --- | --- |
| Can the network realize a target trajectory? | Theorems 4.1–4.5 give conditions for exact realization, local search, and convergence. They also provide infeasibility certificates and lower bounds on structural repairs. A general nonconvex structure search may still miss feasible solutions. |
| What can RC represent? | Theorem 4.7 shows how $K+1$ RC nodes can implement any deterministic output machine with $K$ states, provided the model permits one-hot inputs, full-matrix input modulation, and the required parameters and connections. [The construction in Theorem 4.8](theory/RC_Lean4/Real/Universal.lean#L173) uses a fixed finite number of nodes to simulate one Turing machine step every four ticks. It assumes exact rational arithmetic with no fixed bound on bit length, a specified input/output encoding, and no uniform time limit. |
| When does learning generalize to all lengths? | Theorem 4.12 assumes a deterministic target with at most $K$ states, a common starting state, and an input domain containing all finite strings. Given correct final answers for **every** string from length 0 through $2K-2$, the RC implementation of a smallest consistent model answers correctly at every length. Theorem 4.13 gives a separate risk bound for independent, identically distributed samples. |
| What does the learner retain after an update? | Theorem 4.14 concerns finite-state tasks with a common starting state. The learner receives every correct final answer, starting with the empty string and proceeding by length, then lexicographically within each length. Each accepted update preserves all known answers and uses the fewest behavioral states consistent with the evidence so far. Theorem 4.15 relates the approximation error of a continuous implementation to the readout margin. |

[Mathematical Proofs and Supplementary Material](theory/appendix-EN.pdf) is the English translation of the December 29, 2026 edition. Appendices A–F give the derivations and proofs. Supplement S1 covers implementation and computational complexity (p. 58). Supplement S2 reports eight experiments and relates their results to the theoretical claims (p. 63).

The [theorem and source code index](theory/README_EN.md#theorems-and-source-code) lists **15 theorems and one corollary** with page numbers in both editions and links to the Lean declarations. The [manuscript verification checklist](theory/RC_Lean4/MANUSCRIPT_CHECKLIST_EN.md) explains the assumptions, proof steps, and scope of all 37 review entries.

The [Lean 4 project guide](theory/RC_Lean4/README_EN.md) explains how to replay the checks and read the original kernel logs for 734 explicit theorems and lemmas across 70 mathematical modules. Experimental data and floating-point implementations require separate verification.

The [offline review table](theory/coverage-EN.html) pairs manuscript excerpts and equations with Lean definitions and proofs. Save [the English HTML file](https://github.com/xiongbaozhao-gif/ReceptorCore/raw/refs/heads/main/theory/coverage-EN.html) as `coverage-EN.html` and open it in a browser to search all 37 entries offline.

## Experiments reported in the paper

[Chapter 5](theory/RC-joint-learning-EN.pdf) reports the following results. In the question-answering experiments, a response counts as correct only if the network emits the entire target sequence, including the stop symbol, within the allotted ticks.

| Experiment | Observation |
| --- | --- |
| Target selection (p. 56) | With predecessor states fixed, accounting for compatibility with upstream states reduced the root mean square error between target and realized states from 0.20181 to 0.00339. |
| Retaining earlier answers (p. 57) | A 1,000-node Chinese question-answering experiment used five paired runs with the same initial weights within each pair. After training on old and new questions together, the method that treats the target trajectory $H$ as an independent variable achieved 100% accuracy on old questions and 99.84% on new ones. Training only on new questions and dropping the constraints on old ones reduced accuracy on old questions to 54.40%. |
| Unseen combinations (pp. 57–58) | A 48-node network learned a shared one-dimensional shift from questions about quantities. It answered all 140 held-out questions correctly in each of five presentation orders, for 700 correct responses in 700 trials. |
| General Chinese question answering (p. 58) | On held-out quantity questions, the 10,000-node network improved from 304/700 complete answers (43.43%) to 356/700 (50.86%). |

**Changing the order of familiar questions and asking unseen questions test different abilities.** In the paired experiment on p. 57, the method that treats $H$ as an independent variable achieved 99.89% accuracy across 20 new orderings of familiar questions and 14.60% on 200 questions excluded from training. Interpreting these scores requires knowing which questions the learner saw and what changed at test time.

[Return to the main paper](theory/RC-joint-learning-EN.pdf)

## Application example · Classifying continuous EMG signals

Continuous electromyography (EMG) poses two demands. During movement, the correct class should win. During rest, the network should suppress unintended outputs. The two behaviors can be measured separately.

**Section 5.8 (p. 60) simulates online adaptation using recorded signals.** On days 2–5 for participant S1 in NinaPro DB6, the system received feedback on 56 of 672 movement trials. Table 5.5 compares the original RC with a revised RC using a causal signal-quality front end. On the remaining 616 trials, correct responses rose from 204 to 220 and silent trials fell from 181 to 21. Wrong-class responses rose from 231 to 375. The system was silent on 160 fewer trials but answered correctly on only 16 more. This is why the evaluation also examines competition between classes and false activations at rest.

**The code in the repository root tests classification across days with fixed weights.** It jointly fits the model using feedback from 168 movements on day 1 for the same participant. It then freezes the weights and compares eight input representations, including raw waveforms and four-band features, on 672 movements over the next four days. At each known movement endpoint, the model chooses one of seven classes. Each input representation is tested with three independent initializations, the original movement order, and five permutations. The training and scoring procedures differ from the online adaptation experiment in Table 5.5.

[Experiment notes in Chinese](EXPERIMENT_README.md) · [State update](rc.py) · [Target search](target.py) · [Response to shared parameters](interaction.py) · [Training](fit.py) · [Cross-day evaluation](test_model.py)

<details>
<summary><strong>Data requirements and commands for the EMG example</strong></summary>

The original experiment used Linux or WSL, Python 3.12, g++, NumPy 2.3.5, and SciPy 1.17.0. Prepare the data in accordance with the [NinaPro DB6 terms of use](https://ninapro.hevs.ch/instructions/DB6.html). Keep Python assertions enabled.

This repository includes the [feedback configurations](feeds/) and a [data provenance record](data/data_audit.json). You need to supply the raw waveforms, feature and label arrays, model weights, frame-level predictions, and full replication package separately for the checks that use them.

**Four-band features.** This run requires the ten feature and label files from `RC_EMG_波形与特征对照_复现实验与逐动作记录.zip`, with paths from `data/S1_D1_T1.npz` through `data/S1_D5_T2.npz`. Run the following commands from the root of a separate working copy to avoid overwriting existing results.

```bash
python3 -m pip install -r requirements.txt
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1
bash build.sh
python3 fit.py four 3117
python3 test_model.py four 3117
```

Training writes the model and fit logs to `results/four-168-3117-1/`. The evaluation script reads from this directory.

**Raw waveforms.** This run also needs `raw/*.npy`. The [fetch.py](fetch.py) script reads authorized local MAT files or attempts to retrieve the raw data. It checks the ten existing NPZ files, so MAT files alone are insufficient.

```bash
python3 fetch.py
python3 fit.py raw 3117
python3 test_model.py raw 3117
```

The [input construction code](inputs.py) and [signal front end](frontend.py) define the input representations. The [build script](build.sh) compiles the forward computation library from [tick.cpp](tick.cpp). To run [verify.py](verify.py), [restore_check.py](restore_check.py), or [rerun.sh](rerun.sh), follow the [original experiment notes](EXPERIMENT_README.md) and supply the required directories from the replication package, including `audit/`, `reference/`, `results/`, and `metrics/`. A full rerun requires a fresh output path that does not yet exist.

</details>
