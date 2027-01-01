[简体中文](正文核对表.md) · **English**

# Formal verification and review of the ReceptorCore manuscript

*ReceptorCore: Joint Learning of States, Parameters, and Computational Structure* · December 31, 2026

[English main paper](../RC-joint-learning-EN.pdf) · [Theorems and source code](../README_EN.md#theorems-and-source-code) · [English mathematical appendix](../appendix-EN.pdf) · [ReceptorCore home](../../README_EN.md)

## Scope of the review

The review maps all 15 numbered theorems and Corollary 4.1 to formal statements and proofs. It groups the remaining proof obligations into 21 further entries. The 37 entries include one counterexample and one review of the scope of an algorithm. The Lean kernel checks formal declarations. Matching a passage in the paper to a declaration requires mathematical judgment. Several theorems may support a single entry, and an independent construction may give an alternative proof.

- **Section 2.2.4** specifies the threshold cases for the ellipsoid. A direction that one firing group does not read may still be subject to other constraints.
- **Section 3.1.3** distinguishes an optimal value from parameters that attain it. Theorem 4.1 gives a necessary and sufficient condition for the same set of shared parameters.
- **Theorems 4.4 and 4.7** include, respectively, a new construction for the converse and the boundary case in which the absolute perturbation of a coordinate equals one.
- **Theorem 4.8** constructs an RC with rational weights directly from mathlib’s `Turing.TM0`. The review also verifies the transformation of the saturating activation used in the paper. A partial function on binary strings is interpreted through a finite-control TM0 machine with specified input and output encodings. The proof uses no external universal-network theorem as an axiom. Its scope excludes a line-by-line formalization of the original literature and a proof of every equivalence between definitions of computability.
- **Section 4.5.2** has a machine-checked counterexample to the converse reading of the original claim. Agreement on known final answers identifies candidates for merging. A valid merge also requires closure under shared transitions and consistency with all known labels.
- **Theorems 4.14 and 4.15** address different settings. Theorem 4.14 requires a common starting state and complete, ordered feedback. Theorem 4.15 also addresses continuous operation and updates that change state dimension. The machine proofs do not establish global completeness for arbitrary searches in Algorithm 1 or a general polynomial complexity bound. Floating-point implementations, experimental results, and external materials fall outside their scope.
- **Section 5.1** distinguishes a relative net decrease in accuracy from the paired forgetting rate. Following project record [R12], the revised paper measures the fraction of previously correct answers that become incorrect for each initialization, then averages the fractions. The original measurements are unchanged. The BPTT retest times in §5.3 come from [R13].

## Manuscript versions and page numbers

The baseline was version 6 of the editable, abridged manuscript in the project library (`RC_联合学习_精简正文_可编辑版.docx`). Versions 5 and 6 have identical paragraph text and equation text throughout Chapters 2–4. The review also checked version 2 of the 59-page LaTeX PDF. The revised manuscript was saved separately as `RC_联合学习_正稿形式化校订版.docx`, preserving the original. The [source file record](source-document.txt) lists the input checksums.

For each numbered result, **English** and **Chinese** give its first page in the current 64-page translation and 81-page revision. **Original** gives its first page in the 59-page PDF used for the review. Page references for the other entries point to the relevant section headings in the English paper.

## Verification records

The [main project](transcripts/full/) contains 69 mathematical modules, including the aggregate import, and 723 explicit declarations. Chapter 5 has a separate [metrics module](Metrics/Metrics.lean) with its own [replay of 11 declarations](transcripts/metrics/). Together these cover 70 modules and 734 explicitly written theorems and lemmas, of which 715 are public and 19 are private.

The review retained all 472 declarations from the previous round, checked that the existing mathematical modules were byte-for-byte identical, and added 262 declarations. The proof modules occupy 11,393 lines, or 9,126 after removing comments, blank lines, and imports. This count includes definitions, statements, and proofs. It excludes verification scripts and dependencies.

The key declarations in each entry are a guide to the proof. The [complete declaration list](全部声明.tsv) records every explicit declaration and its check result. The [manuscript correspondence table](正文定位.tsv) gives the entry number, paragraph indices, theorem name, Lean file, starting line, and kernel record. Paragraph indices start at zero and count direct paragraphs of the DOCX body without expanding tables. Where earlier equation numbers and retained source names differ, follow the correspondence table. In [RC/Physical.lean](RC/Physical.lean), `D` denotes the reception modulation matrix called `B` in the paper. Teaching round $j$ corresponds to zero-based index $j-1$.

### Replaying the checks

From the Lean project directory, run both checks in sequence with the following command. Replace the example path with the root of the prepared mathlib4 project. See the [project guide](README_EN.md) for the environment and setup.

```bash
python3 verify_all.py --mathlib /path/to/mathlib4 --jobs 3
```

[`verify.py`](verify.py) checks only the main project. The two checks maintain separate logs and write current lists for the [main project](transcripts/full/theorems.tsv) and [metrics module](transcripts/metrics/theorems.tsv). The combined list above is the snapshot supplied with the release. A rerun replaces the corresponding local logs.

## Evidence by topic

1. [Numbered theorems and corollary](#numbered-theorems-and-corollary)
2. [Equations and arguments in Chapters 2 and 3](#equations-and-arguments-in-chapters-2-and-3)
3. [Computational protocols, counterexamples, and limits of learning](#computational-protocols-counterexamples-and-limits-of-learning)
4. [Evaluation metrics in Chapter 5](#evaluation-metrics-in-chapter-5)

Each entry gives the result, its assumptions, and the proof or scope of the check. **Retained** and **Added** indicate whether a Lean declaration came from the previous verification round or was introduced in this one.

## Numbered theorems and corollary

### Theorem 4.1. Exact realization of fixed target trajectories

**Cross-checked** · English p. 33 · Chinese p. 42 · Original p. 32

- **Result**  For each admissible set of shared parameters, realizing the given trajectories tick by tick is equivalent to satisfying all equalities and saturation inequalities simultaneously. Feasibility asks whether there exists one such parameter set for all the constraints.
- **Assumptions**  Each target trajectory agrees with the initial state of its episode, and all coordinates lie in the clipping interval. Either the inputs are fixed or the readout and feedback protocol have been verified on the candidate branch.
- **Proof**  First show that the actual drive is affine in the parameters for a given predecessor state. Characterize the three cases for the preimage under clipping, then proceed by induction over time. Partial supervision allows intermediate behaviors to remain unknown. Actual external feedback cannot simply be treated as given.

**Key Lean declarations**

- [`RC.Trajectory.clip_preimage`](Real/Trajectory.lean#L26) · `Real/Trajectory.lean:26` · Retained
- [`RC.InverseLink.physical_affine`](Real/InverseLink.lean#L90) · `Real/InverseLink.lean:90` · Retained
- [`RC.Trajectory.exact_trajectory`](Real/Trajectory.lean#L115) · `Real/Trajectory.lean:115` · Retained
- [`RC.InverseLink.fixed_branch`](Real/InverseLink.lean#L102) · `Real/InverseLink.lean:102` · Retained
- [`RC.InverseLink.closed_loop_iff`](Real/InverseLink.lean#L259) · `Real/InverseLink.lean:259` · Retained
- [`RC.InverseLink.partial_feedback_iff`](Real/InverseLink.lean#L363) · `Real/InverseLink.lean:363` · Retained

### Theorem 4.2. A local feasibility criterion for autonomous target search

**Cross-checked** · English p. 35 · Chinese p. 45 · Original p. 34

- **Result**  The criterion is necessary and sufficient only for the conservative subproblem. The lower bound on the remainder then implies feasibility for the actual behavior. The converse does not follow.
- **Assumptions**  The set of constraint rows is finite and nonempty. The set of admissible increments is compact and convex and contains zero. The full behavioral Jacobian is used, and the error bound for each row covers the increments under consideration.
- **Proof**  Strict separation yields a nonnegative dual direction. Normalize it and prove that the support values and the maximum gap are attained. Substituting the derivative and remainder for the actual time window gives parameters that satisfy the behavioral requirements under the actual dynamics.

**Key Lean declarations**

- [`RC.Separation.normalized_multiplier`](Real/Separation.lean#L64) · `Real/Separation.lean:64` · Retained
- [`RC.Separation.support_attained`](Real/Separation.lean#L112) · `Real/Separation.lean:112` · Retained
- [`RC.Separation.maximum_attained`](Real/Separation.lean#L131) · `Real/Separation.lean:131` · Retained
- [`RC.Separation.equation_4_1`](Real/Separation.lean#L189) · `Real/Separation.lean:189` · Retained
- [`RC.Separation.matrix_equation_4_1`](Real/Separation.lean#L284) · `Real/Separation.lean:284` · Retained
- [`RC.LocalLink.Window.conservative_iff`](Real/LocalLink.lean#L205) · `Real/LocalLink.lean:205` · Retained
- [`RC.LocalLink.Window.smooth_conservative_rollout`](Real/LocalLink.lean#L235) · `Real/LocalLink.lean:235` · Retained

### Theorem 4.3. Local quadratic convergence of the residual under minimum-norm joint corrections

**Cross-checked** · English p. 36 · Chinese p. 46 · Original p. 35

- **Result**  The actual constraint violation satisfies a quadratic recurrence, the iterates remain in the admissible ball, and the parameters converge to a limit that is feasible under the actual dynamics. The result asserts neither convergence from arbitrary initializations nor quadratic decay of the parameter error.
- **Assumptions**  The closed ball of radius $R$ is admissible and lies on a single smooth branch. The Jacobian is $L$-Lipschitz, and at every point in the ball the linearized problem admits a correction of norm at most $\kappa\varepsilon$. Initially, $L\kappa^2\varepsilon_0/2\le 1/2$ and $2\kappa\varepsilon_0\lt R$.
- **Proof**  Construct each step by projection onto a closed convex set. Bound the actual residual using the second-order remainder and control cumulative displacement by summing the step lengths. A separate argument shows that a common direction at the center provides a verifiable sufficient condition. Feasibility of the limit is derived without assuming it.

**Key Lean declarations**

- [`RC.Convergence.minimum_exists`](Real/Convergence.lean#L110) · `Real/Convergence.lean:110` · Retained
- [`RC.Convergence.quadratic_remainder`](Real/Convergence.lean#L126) · `Real/Convergence.lean:126` · Retained
- [`RC.Convergence.one_step`](Real/Convergence.lean#L188) · `Real/Convergence.lean:188` · Retained
- [`RC.Convergence.minimum_iteration`](Real/Convergence.lean#L295) · `Real/Convergence.lean:295` · Retained
- [`RC.Direction.region_from_center`](Real/Direction.lean#L33) · `Real/Direction.lean:33` · Retained
- [`RC.LocalLink.Window.unique_step`](Real/LocalLink.lean#L167) · `Real/LocalLink.lean:167` · Retained
- [`RC.LocalLink.Window.rollout_convergence`](Real/LocalLink.lean#L175) · `Real/LocalLink.lean:175` · Retained

### Theorem 4.4. Linear infeasibility certificate

**Additional proof** · English p. 37 · Chinese p. 48 · Original p. 36

- **Result**  Both directions are now proved. The linear system $Ax\le b$ is infeasible if and only if there is a nonnegative multiplier vector $\lambda$ such that $A^\top\lambda=0$ and the weighted sum of the right-hand sides satisfies $\lambda^\top b\lt 0$.
- **Assumptions**  There are finitely many rows and columns, the constraints are linear inequalities, and the unknown vector is otherwise unrestricted. Any variable bounds must be included in the system. For an unknown trajectory, infeasibility carries back to the original problem only if the outer relaxation covers the specified domain.
- **Proof**  Eliminate the variables one column at a time and recover a feasible point by back-substitution when possible. If the reduced system yields a contradiction, lift the multipliers to the original system. In the other direction, a nonnegative weighted sum yields a contradiction. The argument never assumes the existence of a certificate.

**Key Lean declarations**

- [`RC.FarkasFull.pivot_step`](Real/FarkasFull.lean#L144) · `Real/FarkasFull.lean:144` · Added
- [`RC.FarkasFull.back_substitute`](Real/FarkasFull.lean#L79) · `Real/FarkasFull.lean:79` · Added
- [`RC.FarkasFull.lift_certificate`](Real/FarkasFull.lean#L156) · `Real/FarkasFull.lean:156` · Added
- [`RC.FarkasFull.alternative`](Real/FarkasFull.lean#L176) · `Real/FarkasFull.lean:176` · Added
- [`RC.FarkasFull.equation_4_2`](Real/FarkasFull.lean#L204) · `Real/FarkasFull.lean:204` · Added
- [`RC.Certificate.outer_infeasible`](Real/Certificate.lean#L44) · `Real/Certificate.lean:44` · Retained

### Theorem 4.5. A necessary cut for structural repair

**Additional proof** · English p. 38 · Chinese p. 48 · Original p. 36

- **Result**  Every set of edits feasible under the actual dynamics must satisfy $\lambda^\top D y\ge\delta$. If the maximum positive contribution per edit is $r_{\max}\gt 0$, at least $\lceil\delta/r_{\max}\rceil$ edits are required. If $r_{\max}=0$, no combination of the proposed edits can resolve the conflict.
- **Assumptions**  In common variable coordinates, each point that is actually feasible after repair must lie in the corresponding linear outer relaxation. The edit variables are binary, and the current contradiction gap is strictly positive.
- **Proof**  Eliminate the parameter term, sum the contributions of the enabled edits, and use integrality of the edit count. Each certificate gives only a necessary condition. Even a candidate satisfying every repair cut must still be checked under the actual recurrence.

**Key Lean declarations**

- [`RC.Certificate.repair_cut`](Real/Certificate.lean#L52) · `Real/Certificate.lean:52` · Retained
- [`RC.RepairLink.necessary_edit`](Real/RepairLink.lean#L87) · `Real/RepairLink.lean:87` · Retained
- [`RC.FarkasFull.gain_exact`](Real/FarkasFull.lean#L229) · `Real/FarkasFull.lean:229` · Added
- [`RC.FarkasFull.gain_bound`](Real/FarkasFull.lean#L256) · `Real/FarkasFull.lean:256` · Added
- [`RC.FarkasFull.edit_count`](Real/FarkasFull.lean#L268) · `Real/FarkasFull.lean:268` · Added
- [`RC.FarkasFull.no_edit`](Real/FarkasFull.lean#L281) · `Real/FarkasFull.lean:281` · Added

### Theorem 4.6. Minimum number of behavioral states

**Cross-checked** · English p. 39 · Chinese p. 50 · Original p. 37

- **Result**  The number of equivalence classes of histories defined by agreement of their responses to every finite suffix is the minimum number of deterministic behavioral states required for exact realization.
- **Assumptions**  The domain contains all finite words. All words share a common starting state, final answers are deterministic, and the full state includes all information needed by the readout and the protocol. The finite counting argument assumes that the number $K$ of classes is finite.
- **Proof**  Appending a symbol on the right preserves equivalence, and the empty suffix determines the output. Taking the equivalence classes as states attains the upper bound. Merging two distinguishable prefixes in any realization would contradict determinism. The behavioral state count gives no lower bound on the number of physical nodes.

**Key Lean declarations**

- [`RC.behaviorClass_eq_iff`](RC/Generalization.lean#L75) · `RC/Generalization.lean:75` · Retained
- [`RC.future_step`](RC/Generalization.lean#L79) · `RC/Generalization.lean:79` · Retained
- [`RC.quotient_resp`](RC/Generalization.lean#L94) · `RC/Generalization.lean:94` · Retained
- [`RC.quotient_exact`](RC/Generalization.lean#L105) · `RC/Generalization.lean:105` · Retained
- [`RC.suffix_eq_of_state_eq`](RC/Generalization.lean#L37) · `RC/Generalization.lean:37` · Retained
- [`RC.quotient_minimal`](RC/Generalization.lean#L112) · `RC/Generalization.lean:112` · Retained

### Theorem 4.7. A unified realization of finite-state computation

**Additional proof** · English p. 40 · Chinese p. 51 · Original p. 38

- **Result**  One constant coordinate and $K$ bipolar state coordinates realize every transition. The proof now covers pre-clipping perturbations of infinity norm at most $1$ at every tick, including equality.
- **Assumptions**  The admissible setup permits one-hot inputs, full-matrix modulation of reception, the constructed parameters, and the encoded starting state. The firing groups use a common positive scale matrix $\Sigma=\sigma I$ with $\sigma\gt 0$, a common bias, and an admissible threshold.
- **Proof**  Compute the actual drive, whose coordinates are $\pm2$, and handle the closed endpoints coordinate by coordinate. Then compute the unit-norm centers and the uniform minimum margin, and show that the correct group clears the threshold and wins the competition. The silence label has no physical firing group. A separate stopping label may be retained.

**Key Lean declarations**

- [`RC.Physical.drive_phi`](RC/Physical.lean#L144) · `RC/Physical.lean:144` · Retained
- [`RC.Bridge.drive_eq`](Real/Bridge.lean#L54) · `Real/Bridge.lean:54` · Retained
- [`RC.Bridge.run_encoded`](Real/Bridge.lean#L85) · `Real/Bridge.lean:85` · Retained
- [`RC.BatchPhysical.boundary_step`](Real/BatchPhysical.lean#L15) · `Real/BatchPhysical.lean:15` · Added
- [`RC.BatchPhysical.boundary_run`](Real/BatchPhysical.lean#L30) · `Real/BatchPhysical.lean:30` · Added
- [`RC.BatchPhysical.covariance`](Real/BatchPhysical.lean#L55) · `Real/BatchPhysical.lean:55` · Added
- [`RC.BatchPhysical.sharp_margin`](Real/BatchPhysical.lean#L67) · `Real/BatchPhysical.lean:67` · Added
- [`RC.BatchPhysical.visible_decision`](Real/BatchPhysical.lean#L107) · `Real/BatchPhysical.lean:107` · Added
- [`RC.BatchPhysical.theorem_4_7`](Real/BatchPhysical.lean#L128) · `Real/BatchPhysical.lean:128` · Added

### Corollary 4.1. Exact realization of a finite set of consistent episodes

**Additional proof** · English p. 41 · Chinese p. 53 · Original p. 39

- **Result**  Construct a finite prefix machine and realize it in a physical bipolar RC system. For the set $P$ of distinct prefixes and the sample words $w_1,\ldots,w_R$, the node count satisfies $N\le |P|+1\le 2+\sum_{r=1}^R |w_r|$.
- **Assumptions**  The set of words is finite, each input has a unique label, the output type is nonempty, and the prefix set includes the root. The physical assumptions of Theorem 4.7 apply.
- **Proof**  Merge duplicate prefixes and complete the transitions. Show that reading each sample word takes the prefix machine to the state named by that word. Each word contributes at most its length in nonempty prefixes. The result establishes realizability only for the finite sample.

**Key Lean declarations**

- [`RC.Batch.prefix_run`](Real/Batch.lean#L20) · `Real/Batch.lean:20` · Retained
- [`RC.Batch.prefix_fit`](Real/Batch.lean#L34) · `Real/Batch.lean:34` · Retained
- [`RC.BatchPhysical.prefix_count`](Real/BatchPhysical.lean#L165) · `Real/BatchPhysical.lean:165` · Added
- [`RC.BatchPhysical.corollary_4_1`](Real/BatchPhysical.lean#L190) · `Real/BatchPhysical.lean:190` · Added

### Theorem 4.8. Universal computational expressiveness

**Independent construction** · English p. 42 · Chinese p. 53 · Original p. 40

- **Result**  Each `TM0` machine with finite control corresponds to a fixed finite set of rational weights. Four ticks simulate one machine step, and the protocol specifies how to observe halting and the result. For every pair of finite binary input and output strings, the proof establishes both directions of the equivalence between the graphs of the two partial functions.
- **Assumptions**  The construction uses exact rational arithmetic, a finite alphabet and control table, variable precision, and no uniform time bound. The input is encoded in the initial state. The output is read and decoded at ticks $4n$.
- **Proof**  The coordinate transformation for saturated networks cited in the main paper has been verified. An independent construction compiles the `TM0` transitions in `mathlib` directly into a finite RC system. The proof establishes trajectory correspondence step by step, then proves output equivalence and handles nonhalting computations. The existence of an external universal network is never taken as an axiom.

**Key Lean declarations**

- [`RC.Rational.conjugate`](Real/RationalRC.lean#L27) · `Real/RationalRC.lean:27` · Added
- [`RC.Rational.with_input`](Real/RationalRC.lean#L74) · `Real/RationalRC.lean:74` · Added
- [`RC.Rational.all_inputs`](Real/RationalRC.lean#L88) · `Real/RationalRC.lean:88` · Added
- [`RC.Rational.Layer.matrix`](Real/RationalRC.lean#L131) · `Real/RationalRC.lean:131` · Added
- [`RC.Rational.pipe_four`](Real/RationalRC.lean#L157) · `Real/RationalRC.lean:157` · Added
- [`RC.TapeCode.injective`](Real/TapeCode.lean#L94) · `Real/TapeCode.lean:94` · Added
- [`RC.TapeLayers.four`](Real/TapeLayers.lean#L164) · `Real/TapeLayers.lean:164` · Added
- [`RC.Universal.compile`](Real/Universal.lean#L153) · `Real/Universal.lean:153` · Added
- [`RC.Universal.theorem_4_8`](Real/Universal.lean#L173) · `Real/Universal.lean:173` · Added
- [`RC.BinaryIO.machine`](Real/BinaryIO.lean#L84) · `Real/BinaryIO.lean:84` · Added
- [`RC.BinaryIO.binary_graph`](Real/BinaryIO.lean#L111) · `Real/BinaryIO.lean:111` · Added
- [`RC.BinaryIO.nonhalting`](Real/BinaryIO.lean#L120) · `Real/BinaryIO.lean:120` · Added

### Theorem 4.9. Solving jointly for shared states from finitely many episodes

**Additional proof** · English p. 43 · Chinese p. 56 · Original p. 41

- **Result**  The finite constraints on prefix states, shared transitions, and the readout table have a solution if and only if a consistent machine with at most $k$ states exists. The first feasible capacity is the minimum capacity.
- **Assumptions**  The set of final answers is finite and consistent. The readout is constrained only on supervised words. Lean uses zero-based indexing, so the root numbered $1$ in the main paper corresponds to `0` in `Fin k`.
- **Proof**  To obtain a constraint assignment from a smaller machine, renumber its states and pad it to $k$ states. For the converse, use induction on prefixes. The number of prefixes bounds the search for the first feasible capacity. The proof also establishes that the result depends only on observed labels. It does not verify the efficiency of an external solver.

**Key Lean declarations**

- [`RC.Capacity.state_exact`](Real/Capacity.lean#L48) · `Real/Capacity.lean:48` · Added
- [`RC.Capacity.fit`](Real/Capacity.lean#L56) · `Real/Capacity.lean:56` · Added
- [`RC.Capacity.assign`](Real/Capacity.lean#L61) · `Real/Capacity.lean:61` · Added
- [`RC.Capacity.rename_pad`](Real/Capacity.lean#L72) · `Real/Capacity.lean:72` · Added
- [`RC.Capacity.theorem_4_9`](Real/Capacity.lean#L108) · `Real/Capacity.lean:108` · Added
- [`RC.Capacity.observed_only`](Real/Capacity.lean#L117) · `Real/Capacity.lean:117` · Added
- [`RC.Capacity.prefix_capacity`](Real/Capacity.lean#L126) · `Real/Capacity.lean:126` · Added
- [`RC.Capacity.first_exists`](Real/Capacity.lean#L131) · `Real/Capacity.lean:131` · Added
- [`RC.Capacity.first_minimal`](Real/Capacity.lean#L138) · `Real/Capacity.lean:138` · Added

### Theorem 4.10. Exact correction of a shared transition across ticks

**Additional proof** · English p. 45 · Chinese p. 58 · Original p. 43

- **Result**  When a single edge is redirected, the behavior is unchanged on the entire domain if the original and new destinations give identical responses to every common suffix. Otherwise the first difference occurs at $\alpha a v^{\ast}$, where $v^{\ast}$ is the earliest distinguishing suffix. The result gives a necessary and sufficient criterion for correcting the current word while preserving the answers to all earlier words.
- **Assumptions**  Use a fixed order by increasing length, breaking ties lexicographically. The word $\alpha$ is the earliest word reaching the source state. Only the specified transition on symbol $a$ changes. All other transitions and the readout remain fixed.
- **Proof**  Prove an exact telescoping identity for the difference of two noncommutative products, using the modified prefix and the original suffix in each term. This accounts for every repeated traversal of the changed edge. The proof then relates the criterion to the dynamic null space and shows that the correction to the physical reception matrix has rank at most one.

**Key Lean declarations**

- [`RC.TransferProduct.telescoping`](Real/TargetValue.lean#L99) · `Real/TargetValue.lean:99` · Added
- [`RC.Difference.telescoping`](RC/Difference.lean#L59) · `RC/Difference.lean:59` · Retained
- [`RC.Difference.edge_expansion_hot`](RC/Difference.lean#L123) · `RC/Difference.lean:123` · Retained
- [`RC.Difference.no_divergence`](RC/Difference.lean#L221) · `RC/Difference.lean:221` · Retained
- [`RC.Difference.first_divergence_exists`](RC/Difference.lean#L330) · `RC/Difference.lean:330` · Retained
- [`RC.Difference.local_inverse`](RC/Difference.lean#L347) · `RC/Difference.lean:347` · Retained
- [`RC.Kernel.kernel_local_inverse`](Real/Kernel.lean#L85) · `Real/Kernel.lean:85` · Retained
- [`RC.Physical.delta_D`](RC/Physical.lean#L223) · `RC/Physical.lean:223` · Retained
- [`RC.Kernel.physical_rank`](Real/Kernel.lean#L149) · `Real/Kernel.lean:149` · Retained

### Theorem 4.11. Finite distinguishing length

**Cross-checked** · English p. 46 · Chinese p. 60 · Original p. 44

- **Result**  For two deterministic output machines with $K$ and $k$ states, checking agreement on every word of length at most $K+k-2$ suffices to establish agreement on all finite words.
- **Assumptions**  The starting states are fixed, the comparison uses complete final answers, and the empty word is allowed. The machines use the same alphabet and output semantics.
- **Proof**  Bound the depth at which states can be distinguished in the disjoint union of the two machines, then transfer equivalence of the roots back to the original machines. The bound limits word length. The number of words to check also depends on the alphabet.

**Key Lean declarations**

- [`RC.depth_step`](RC/Generalization.lean#L134) · `RC/Generalization.lean:134` · Retained
- [`RC.distinguishing_bound`](RC/Generalization.lean#L228) · `RC/Generalization.lean:228` · Retained
- [`RC.joined_left`](RC/Generalization.lean#L252) · `RC/Generalization.lean:252` · Retained
- [`RC.joined_right`](RC/Generalization.lean#L258) · `RC/Generalization.lean:258` · Retained
- [`RC.machines_agree`](RC/Generalization.lean#L266) · `RC/Generalization.lean:266` · Retained
- [`RC.generalization`](RC/Generalization.lean#L294) · `RC/Generalization.lean:294` · Retained

### Theorem 4.12. Generalization to all lengths under final-answer supervision

**Additional proof** · English p. 47 · Chinese p. 60 · Original p. 44

- **Result**  Compiling the first consistent table obtained by Theorem 4.9 into a bipolar RC system with $k+1$ nodes yields agreement with the true final answers on every finite word under the actual dynamics.
- **Assumptions**  At most $K$ states suffice to realize the true rule. All finite words are admissible and share a common starting state. Correct labels cover every word of length at most $2K-2$. Verified distinguishing coverage within the capacity bound can replace this length-based coverage.
- **Proof**  Consistency of the true machine implies $k\le K$. Theorem 4.11 extends agreement to all lengths. The threshold and winner-selection argument of Theorem 4.7 then proves agreement of actual firing decisions. Finiteness and consistency of the sample alone do not suffice.

**Key Lean declarations**

- [`RC.Observation.complete_coverage`](Real/Observation.lean#L44) · `Real/Observation.lean:44` · Retained
- [`RC.Observation.agreement_iff`](Real/Observation.lean#L50) · `Real/Observation.lean:50` · Retained
- [`RC.BatchPhysical.certified_bipolar`](Real/BatchPhysical.lean#L254) · `Real/BatchPhysical.lean:254` · Added
- [`RC.BatchPhysical.theorem_4_12`](Real/BatchPhysical.lean#L279) · `Real/BatchPhysical.lean:279` · Added
- [`RC.Capacity.first_to_all_lengths`](Real/Capacity.lean#L141) · `Real/Capacity.lean:141` · Added

### Theorem 4.13. A generalization risk bound for a finite family of shared models

**Additional proof** · English p. 48 · Chinese p. 61 · Original p. 45

- **Result**  With probability at least $1-\delta$, every consistent model within the capacity bound has error rate at most $\varepsilon$ under the sampling distribution. Conversion to a bipolar RC system preserves this risk.
- **Assumptions**  The capacity bound is fixed before sampling, final answers are accurate, and the training words are drawn independently from the same distribution. Realizability ensures that at least one consistent model exists, ruling out a vacuous claim about an empty class.
- **Proof**  Count the possible choices of root, transitions, and output labels on numbered states. Use the product formula for rectangular events under independent sampling and a finite union bound to control the probability that any high-error model remains consistent. Then substitute the sample-size threshold. The argument does not assume the risk bound it proves.

**Key Lean declarations**

- [`RC.Risk.table_card`](Real/Risk.lean#L40) · `Real/Risk.lean:40` · Retained
- [`RC.Risk.model_card`](Real/Risk.lean#L45) · `Real/Risk.lean:45` · Retained
- [`RC.Risk.fit_probability`](Real/Risk.lean#L170) · `Real/Risk.lean:170` · Retained
- [`RC.Risk.finite_risk`](Real/Risk.lean#L192) · `Real/Risk.lean:192` · Retained
- [`RC.Risk.log_sample_bound`](Real/Risk.lean#L206) · `Real/Risk.lean:206` · Retained
- [`RC.Prior.log_capacity`](Real/Prior.lean#L31) · `Real/Prior.lean:31` · Added
- [`RC.Prior.theorem_4_13`](Real/Prior.lean#L45) · `Real/Prior.lean:45` · Added
- [`RC.BatchPhysical.prediction_risk`](Real/BatchPhysical.lean#L289) · `Real/BatchPhysical.lean:289` · Added
- [`RC.BatchPhysical.iid_minimum_bipolar`](Real/BatchPhysical.lean#L295) · `Real/BatchPhysical.lean:295` · Added

### Theorem 4.14. Continual learning with ordered feedback on final answers

**Cross-checked** · English p. 49 · Chinese p. 63 · Original p. 46

- **Result**  The result gives an online update procedure that preserves earlier final answers, attains the minimum number of behavioral states at every stage, and admits a realization with $k_j+1$ nodes at stage $j$. The current table, the current input word, and its final answer suffice to execute the verified recursive update.
- **Assumptions**  The alphabet is finite and nonempty. Every word starts from the same full state. Accurate feedback begins with the empty word and covers all words without omissions, in order of increasing length and lexicographically within each length. State is carried forward within a word. Independent words each begin at the common starting state.
- **Proof**  Verify copying, redirection, and relabeling. Maintain the invariants for access words and distinguishing witnesses, then induct over training stages. The proof establishes that the update depends only on observed answers and that the snapshot interface is equivalent to the recursive procedure. The learner need not be given $K$.

**Key Lean declarations**

- [`RC.Online.initial_ok`](RC/Invariant.lean#L35) · `RC/Invariant.lean:35` · Retained
- [`RC.Online.at_edge`](RC/Invariant.lean#L65) · `RC/Invariant.lean:65` · Retained
- [`RC.Online.split_certificate`](RC/Invariant.lean#L72) · `RC/Invariant.lean:72` · Retained
- [`RC.Online.Pending.afterCopy`](RC/Invariant.lean#L99) · `RC/Invariant.lean:99` · Retained
- [`RC.Online.repair_correct`](RC/Repair.lean#L18) · `RC/Repair.lean:18` · Retained
- [`RC.Online.update_ok`](RC/Stream.lean#L92) · `RC/Stream.lean:92` · Retained
- [`RC.Online.theorem_three`](RC/Stream.lean#L118) · `RC/Stream.lean:118` · Retained
- [`RC.Online.minimum`](RC/Deployment.lean#L30) · `RC/Deployment.lean:30` · Retained
- [`RC.Online.no_forgetting`](RC/Deployment.lean#L63) · `RC/Deployment.lean:63` · Retained
- [`RC.Online.only_observed`](RC/Stream.lean#L128) · `RC/Stream.lean:128` · Retained
- [`RC.Online.snapshot_exact`](RC/Snapshot.lean#L222) · `RC/Snapshot.lean:222` · Retained
- [`RC.EndToEnd.earliest_merge`](Real/EndToEnd.lean#L279) · `Real/EndToEnd.lean:279` · Retained
- [`RC.EndToEnd.trained_decision`](Real/EndToEnd.lean#L246) · `Real/EndToEnd.lean:246` · Retained

### Theorem 4.15. Approximate continuous realization and control of behavioral error

**Additional proof** · English p. 52 · Chinese p. 67 · Original p. 48

- **Result**  The actual recurrence yields a per-tick error bound, a sum of products of time-varying gains, a geometric bound under contraction, and $\limsup_{t\to\infty}e_t\le\eta/(1-L)$. Transferring these bounds to competition, threshold, silence, and stopping decisions requires the corresponding decision margins.
- **Assumptions**  The actual and reference domains are forward invariant, and the representation maps the actual domain into the reference domain. The Lipschitz bound is required only on that domain. The long-term contraction bound additionally requires a uniform constant $L\lt 1$.
- **Proof**  Use the triangle inequality and domain invariance to derive the one-step recurrence. Induction over time retains the product of all subsequent gains for each error term. The ideal score gap must strictly exceed the sum of the readout errors for the two competing classes.

**Key Lean declarations**

- [`RC.Execution.step_bound`](Real/Execution.lean#L13) · `Real/Execution.lean:13` · Retained
- [`RC.ErrorBounds.product_estimate`](Real/ErrorBounds.lean#L38) · `Real/ErrorBounds.lean:38` · Added
- [`RC.ErrorBounds.geometric_estimate`](Real/ErrorBounds.lean#L59) · `Real/ErrorBounds.lean:59` · Added
- [`RC.ErrorBounds.limsup_estimate`](Real/ErrorBounds.lean#L75) · `Real/ErrorBounds.lean:75` · Added
- [`RC.ErrorBounds.theorem_4_15`](Real/ErrorBounds.lean#L89) · `Real/ErrorBounds.lean:89` · Added
- [`RC.ErrorBounds.on_domain`](Real/InvariantDomain.lean#L9) · `Real/InvariantDomain.lean:9` · Added
- [`RC.Execution.score_bound`](Real/Execution.lean#L57) · `Real/Execution.lean:57` · Retained
- [`RC.Execution.margin_transfer`](Real/Execution.lean#L64) · `Real/Execution.lean:64` · Retained
- [`RC.Execution.correct_symbol`](Real/Execution.lean#L73) · `Real/Execution.lean:73` · Retained
- [`RC.Execution.correct_silence`](Real/Execution.lean#L82) · `Real/Execution.lean:82` · Retained
- [`RC.StableReadout.closed_loop`](Real/StableReadout.lean#L56) · `Real/StableReadout.lean:56` · Retained

## Equations and arguments in Chapters 2 and 3

### Unified dynamics and temporal dependencies

**Cross-checked** · §2.1 (p. 6) · §3.5.2 (p. 31)

- **Result**  Matrix rows index receiving nodes and columns index sending nodes. For a fixed input, the update with reception modulation is affine within each fixed clipping regime. The modulation term is bilinear in the input and the state.
- **Assumptions**  All nodes update synchronously in one tick. Downstream dependencies must account for both $W$ and the input modulation matrices $B$. Dependencies specific to an input branch may be pruned only when that branch is fixed.
- **Proof**  Compare two trajectories. Any difference at the endpoint can be traced back to an initial difference or a difference in the drive due to the parameters. Saturation can cancel a change, so the existence of a path does not guarantee a nonzero effect.

**Key Lean declarations**

- [`RC.Trajectory.clip_range`](Real/Trajectory.lean#L16) · `Real/Trajectory.lean:16` · Retained
- [`RC.Trajectory.receiving_formula`](Real/Trajectory.lean#L54) · `Real/Trajectory.lean:54` · Retained
- [`RC.Trajectory.bilinear`](Real/Trajectory.lean#L61) · `Real/Trajectory.lean:61` · Retained
- [`RC.Trajectory.fixed_input_affine`](Real/Trajectory.lean#L80) · `Real/Trajectory.lean:80` · Retained
- [`RC.Trajectory.affine_piece`](Real/Trajectory.lean#L92) · `Real/Trajectory.lean:92` · Retained
- [`RC.Scope.diagonal_case`](Real/Scope.lean#L12) · `Real/Scope.lean:12` · Retained
- [`RC.Locality.support`](Real/Locality.lean#L20) · `Real/Locality.lean:20` · Retained
- [`RC.Locality.time_path`](Real/Locality.lean#L40) · `Real/Locality.lean:40` · Retained
- [`RC.Locality.saturation_cancels`](Real/Locality.lean#L47) · `Real/Locality.lean:47` · Retained

### Spatiotemporal Gaussian firing and state geometry

**Additional proof** · §2.2.2–2.2.4 (pp. 7–10)

- **Result**  Gaussian activation is maximal at the center and decreases strictly with the quadratic distance. A positive distance threshold gives an ellipsoid. At zero the region collapses to the center, and a negative threshold gives the empty set.
- **Assumptions**  The scale matrix is positive definite, and the selected spatiotemporal coordinates are available. A direction that one group does not read can still affect its competitors or future states.
- **Proof**  Verify the selection matrix and the positive definiteness of the inverse coordinate by coordinate. Then show that positive margins on the distance and the score difference ensure that the target group wins. Treat silence and directions invisible to the readout separately. The margin conditions are sufficient.

**Key Lean declarations**

- [`RC.Gaussian.inverse_spd`](Real/Gaussian.lean#L19) · `Real/Gaussian.lean:19` · Added
- [`RC.Gaussian.maximum_at_center`](Real/Gaussian.lean#L47) · `Real/Gaussian.lean:47` · Added
- [`RC.Gaussian.strictly_decreasing`](Real/Gaussian.lean#L54) · `Real/Gaussian.lean:54` · Added
- [`RC.Gaussian.eligible`](Real/Gaussian.lean#L58) · `Real/Gaussian.lean:58` · Added
- [`RC.Gaussian.ellipsoid`](Real/Gaussian.lean#L79) · `Real/Gaussian.lean:79` · Added
- [`RC.Gaussian.selection_matrix`](Real/Gaussian.lean#L124) · `Real/Gaussian.lean:124` · Added
- [`RC.Gaussian.one_group_convex`](Real/Gaussian.lean#L147) · `Real/Gaussian.lean:147` · Added
- [`RC.Gaussian.collapse`](Real/Gaussian.lean#L189) · `Real/Gaussian.lean:189` · Added
- [`RC.Gaussian.no_negative_threshold`](Real/Gaussian.lean#L196) · `Real/Gaussian.lean:196` · Added
- [`RC.Gaussian.target_iff`](Real/Gaussian.lean#L164) · `Real/Gaussian.lean:164` · Added
- [`RC.Gaussian.target_decision`](Real/Gaussian.lean#L167) · `Real/Gaussian.lean:167` · Added
- [`RC.Gaussian.silence`](Real/Gaussian.lean#L174) · `Real/Gaussian.lean:174` · Added
- [`RC.Gaussian.target_invisible`](Real/Gaussian.lean#L183) · `Real/Gaussian.lean:183` · Added
- [`RC.Gaussian.replace_unread`](Real/Gaussian.lean#L222) · `Real/Gaussian.lean:222` · Added

### The joint objective, trajectory cost, and attainment of the optimum

**Additional proof** · §2.3.3 (p. 13) · §3.1.3 (p. 16)

- **Result**  The explicit joint problem and the problem obtained by substituting the actual trajectory have the same attainable costs, with corresponding optimizers. Taking the infimum first over realizations of each trajectory and then over trajectories gives the same result as taking the infimum directly.
- **Assumptions**  The initial state and protocol are fixed, the feedback recurrence has a unique solution, and the cost and constraints are evaluated on the same candidate. Recovering optimal parameters from an optimal trajectory also requires attainment of the inner infimum for that trajectory.
- **Proof**  Uniqueness of the recurrence allows us to eliminate the trajectory variables. For each candidate trajectory, consider all parameter sets that realize it, assigning the empty set an infimum of $+\infty$. Prove both directions of the correspondence for the infima and for attained optima.

**Key Lean declarations**

- [`RC.JointObjective.window_unique`](Real/JointObjective.lean#L46) · `Real/JointObjective.lean:46` · Retained
- [`RC.JointObjective.explicit_iff`](Real/JointObjective.lean#L55) · `Real/JointObjective.lean:55` · Retained
- [`RC.JointObjective.joint_costs_eq`](Real/JointObjective.lean#L81) · `Real/JointObjective.lean:81` · Retained
- [`RC.JointObjective.equation_2_4`](Real/JointObjective.lean#L120) · `Real/JointObjective.lean:120` · Retained
- [`RC.TargetValue.realization_iff`](Real/TargetValue.lean#L18) · `Real/TargetValue.lean:18` · Added
- [`RC.TargetValue.infinite_iff`](Real/TargetValue.lean#L30) · `Real/TargetValue.lean:30` · Added
- [`RC.TargetValue.search_eq`](Real/TargetValue.lean#L39) · `Real/TargetValue.lean:39` · Added
- [`RC.TargetValue.optimal_iff`](Real/TargetValue.lean#L53) · `Real/TargetValue.lean:53` · Added
- [`RC.TargetValue.realize_best`](Real/TargetValue.lean#L69) · `Real/TargetValue.lean:69` · Added

### Parameters shared across ticks and minimum weighted perturbations

**Additional proof** · §3.2.1–3.2.4 (pp. 17–20) · §4.1.3 (p. 34)

- **Result**  For a feasible system of equalities $Xd=r$, the unique minimum weighted perturbation is $Q^{-1}X^\top(XQ^{-1}X^\top)^\dagger r$. The matrix $X$ may be rank deficient. When $Q$ is the identity operator, the formula reduces to the ordinary pseudoinverse solution.
- **Assumptions**  The spaces are finite-dimensional and real, $Q$ is symmetric positive definite, and the right-hand side lies in the range of $X$. With saturation inequalities, use projection onto the closed convex feasible set. The equality formula no longer applies directly.
- **Proof**  Construct the inverse on the range and the projection onto the orthogonal complement, and verify the four Penrose identities. Derive the multiplier equations and the energy difference. Independent solutions by node are guaranteed to work only under conditions such as Cartesian product constraints and an additive objective.

**Key Lean declarations**

- [`RC.Reachable.lagrangian_derivative`](Real/Reachable.lean#L81) · `Real/Reachable.lean:81` · Added
- [`RC.Reachable.stationary_iff`](Real/Reachable.lean#L90) · `Real/Reachable.lean:90` · Added
- [`RC.Reachable.multiplier_equations`](Real/Reachable.lean#L102) · `Real/Reachable.lean:102` · Added
- [`RC.Weighted.penrose`](Real/Weighted.lean#L141) · `Real/Weighted.lean:141` · Added
- [`RC.Weighted.weighted_solution`](Real/Weighted.lean#L186) · `Real/Weighted.lean:186` · Added
- [`RC.Weighted.equality_minimum`](Real/Weighted.lean#L225) · `Real/Weighted.lean:225` · Added
- [`RC.Reachable.rectangular_penrose`](Real/Reachable.lean#L129) · `Real/Reachable.lean:129` · Added
- [`RC.Reachable.ordinary_minimum`](Real/Reachable.lean#L150) · `Real/Reachable.lean:150` · Added
- [`RC.Weighted.closed_convex`](Real/Weighted.lean#L288) · `Real/Weighted.lean:288` · Added
- [`RC.Optimization.independent_projections`](Real/Optimization.lean#L131) · `Real/Optimization.lean:131` · Retained
- [`RC.Scope.not_separable`](Real/Scope.lean#L42) · `Real/Scope.lean:42` · Retained

### The full temporal response and sensitivity across windows

**Additional proof** · §3.2.5 (p. 20) · §4.2.2 (p. 35)

- **Result**  The derivative of the actual recurrence includes changes in upstream states and the direct effects of the shared parameters. The results give the expansion over three ticks, the derivative of any finite stack of responses, and a first-order expansion whose remainder is little $o$ of the step norm.
- **Assumptions**  The input branch and structure are fixed, and the trajectory avoids clipping breakpoints. A fixed initial state has zero derivative at the window entrance. Consecutive windows carry sensitivity forward along the original trajectory.
- **Proof**  Compute the drive differentials with respect to $W$, $E$, and $B$, then apply the derivative of clipping and the chain rule inductively. Differentiate every temporal copy of a shared parameter along the same increment direction.

**Key Lean declarations**

- [`RC.Sensitivity.kink`](Real/Sensitivity.lean#L39) · `Real/Sensitivity.lean:39` · Retained
- [`RC.Sensitivity.shared_chain`](Real/Sensitivity.lean#L85) · `Real/Sensitivity.lean:85` · Retained
- [`RC.Sensitivity.sensitivity`](Real/Sensitivity.lean#L142) · `Real/Sensitivity.lean:142` · Retained
- [`RC.Sensitivity.full_jacobian`](Real/Sensitivity.lean#L159) · `Real/Sensitivity.lean:159` · Retained
- [`RC.ResponseDetail.physical_blocks`](Real/ResponseDetail.lean#L61) · `Real/ResponseDetail.lean:61` · Added
- [`RC.ResponseDetail.three_steps`](Real/ResponseDetail.lean#L84) · `Real/ResponseDetail.lean:84` · Added
- [`RC.ResponseDetail.step_little_o`](Real/ResponseDetail.lean#L108) · `Real/ResponseDetail.lean:108` · Added
- [`RC.ResponseDetail.third_derivative`](Real/ResponseDetail.lean#L120) · `Real/ResponseDetail.lean:120` · Added
- [`RC.ResponseDetail.stack_derivative`](Real/ResponseDetail.lean#L136) · `Real/ResponseDetail.lean:136` · Added
- [`RC.ResponseDetail.little_o`](Real/ResponseDetail.lean#L142) · `Real/ResponseDetail.lean:142` · Added
- [`RC.LocalLink.Window.continue_derivative`](Real/LocalLink.lean#L130) · `Real/LocalLink.lean:130` · Retained
- [`RC.LocalLink.Window.computed_jacobian`](Real/LocalLink.lean#L145) · `Real/LocalLink.lean:145` · Retained

### The reachable subspace and local geometry

**Additional proof** · §3.2.6 (p. 21) · §4.2.2 (p. 35)

- **Result**  For $z\in\mathrm{range}(L)$, the minimum quadratic cost is $\frac{1}{2}\langle z,(LQ^{-1}L^\top)^\dagger z\rangle$. This quadratic form is positive definite on the reachable subspace.
- **Assumptions**  Use the first-order response of the actual trajectory over the window, with $Q$ symmetric positive definite and reachability imposed explicitly. Any additional restrictions on step size and the parameter domain still require separate checks.
- **Proof**  First show that the stacked response is the actual derivative. Then characterize the reachable directions, prove symmetry of the induced metric, and derive the unique optimal step. A nonzero vector in the orthogonal complement cannot be realized by the linear response even if the quadratic form vanishes on it.

**Key Lean declarations**

- [`RC.ResponseDetail.tangent_iff`](Real/ResponseDetail.lean#L151) · `Real/ResponseDetail.lean:151` · Added
- [`RC.Reachable.derivative`](Real/Reachable.lean#L31) · `Real/Reachable.lean:31` · Added
- [`RC.Reachable.expansion`](Real/Reachable.lean#L42) · `Real/Reachable.lean:42` · Added
- [`RC.Weighted.geometry_symmetric`](Real/Weighted.lean#L206) · `Real/Weighted.lean:206` · Added
- [`RC.Weighted.reachable_positive`](Real/Weighted.lean#L197) · `Real/Weighted.lean:197` · Added
- [`RC.Weighted.orthogonal_not_reachable`](Real/Weighted.lean#L214) · `Real/Weighted.lean:214` · Added
- [`RC.Reachable.rollout_minimum`](Real/Reachable.lean#L51) · `Real/Reachable.lean:51` · Added
- [`RC.Reachable.target_minimum`](Real/Reachable.lean#L165) · `Real/Reachable.lean:165` · Added

### Gaussian readout derivatives in the behavioral Jacobian

**Additional proof** · §3.2.7 (p. 22)

- **Result**  The directional derivative of the actual quadratic distance $q$ along $d$ is $2\langle\Sigma^{-1}(z-\mu),d\rangle$. Composing this derivative with the selection matrix and the temporal response gives the derivative of the behavioral margin.
- **Assumptions**  The scale matrix is positive definite and the trajectory is differentiable. When readout parameters are learned, their parameterization must be differentiable. For the inverse scale, the assumption is stated as differentiability of the precision operator.
- **Proof**  Differentiate the inner product directly and combine the two terms by symmetry. In addition to score differences, silence, and threshold conditions for fixed parameters, derive the direct contributions of the center, precision, bias, and threshold.

**Key Lean declarations**

- [`RC.ScoreDerivative.gradient_apply`](Real/ScoreDerivative.lean#L23) · `Real/ScoreDerivative.lean:23` · Added
- [`RC.ScoreDerivative.square_derivative`](Real/ScoreDerivative.lean#L28) · `Real/ScoreDerivative.lean:28` · Added
- [`RC.ScoreDerivative.square_fderiv`](Real/ScoreDerivative.lean#L45) · `Real/ScoreDerivative.lean:45` · Added
- [`RC.ScoreDerivative.group_derivative`](Real/ScoreDerivative.lean#L61) · `Real/ScoreDerivative.lean:61` · Added
- [`RC.ScoreDerivative.trajectory_formula`](Real/ScoreDerivative.lean#L70) · `Real/ScoreDerivative.lean:70` · Added
- [`RC.ScoreDerivative.distance_margin`](Real/ScoreDerivative.lean#L76) · `Real/ScoreDerivative.lean:76` · Added
- [`RC.ScoreDerivative.competition_margin`](Real/ScoreDerivative.lean#L91) · `Real/ScoreDerivative.lean:91` · Added
- [`RC.ScoreDerivative.silent_margin`](Real/ScoreDerivative.lean#L96) · `Real/ScoreDerivative.lean:96` · Added
- [`RC.ScoreDerivative.joint_apply`](Real/ScoreDerivative.lean#L116) · `Real/ScoreDerivative.lean:116` · Added
- [`RC.ScoreDerivative.joint_square`](Real/ScoreDerivative.lean#L125) · `Real/ScoreDerivative.lean:125` · Added
- [`RC.ScoreDerivative.joint_threshold`](Real/ScoreDerivative.lean#L132) · `Real/ScoreDerivative.lean:132` · Added
- [`RC.ScoreDerivative.joint_score`](Real/ScoreDerivative.lean#L140) · `Real/ScoreDerivative.lean:140` · Added

### Outer relaxations, certificate support, and infeasibility tests with residuals

**Cross-checked** · §3.3.3–3.3.6 (pp. 24–27)

- **Result**  All four bilinear envelope inequalities on a rectangle hold for the exact product. Even with a nonzero residual in the transposed system, infeasibility follows if the contradiction gap strictly exceeds the worst-case residual contribution allowed by the variable bounds.
- **Assumptions**  The variable bounds must be valid, the multipliers nonnegative, and the outer relaxation broad enough to cover every actual candidate in the stated domain. Floating-point errors in a particular computation require rechecking with reliable bounds or exact arithmetic.
- **Proof**  Derive the envelope inequalities from nonnegative products of distances to interval endpoints. Restrict the support of the contradiction to rows with nonzero multipliers, and show that rational certificates remain valid over the reals. Failure of a single target trajectory does not establish infeasibility for arbitrary structures.

**Key Lean declarations**

- [`RC.Certificate.bilinear_envelope`](Real/Certificate.lean#L87) · `Real/Certificate.lean:87` · Retained
- [`RC.Certificate.supported_conflict`](Real/Certificate.lean#L34) · `Real/Certificate.lean:34` · Retained
- [`RC.Certificate.residual_conflict`](Real/Certificate.lean#L67) · `Real/Certificate.lean:67` · Retained
- [`RC.Certificate.outer_infeasible`](Real/Certificate.lean#L44) · `Real/Certificate.lean:44` · Retained
- [`RC.RepairLink.rational_to_real`](Real/RepairLink.lean#L19) · `Real/RepairLink.lean:19` · Retained
- [`RC.RepairLink.lifted_rows`](Real/RepairLink.lean#L66) · `Real/RepairLink.lean:66` · Retained
- [`RC.RepairLink.no_unedited_realization`](Real/RepairLink.lean#L92) · `Real/RepairLink.lean:92` · Retained

### Admissible continuations and predictive states

**Additional proof** · §3.4.1 (p. 28) · §3.4.2 (p. 28)

- **Result**  Equality of the sets of admissible continuations, together with equality of the responses to every such continuation, defines an equivalence relation that is preserved when the same input is appended.
- **Assumptions**  Admissibility depends on the entire word. Histories and continuations are concatenated as strings. An inadmissible continuation receives a marker distinct from every admissible behavior, including admissible silence.
- **Proof**  Extend the partial function to a total function using the marker for inadmissible inputs. Prove that the equivalence class, transition, and admissible readout are independent of the representative chosen. Theorem 4.9 separately addresses consistency with a finite sample.

**Key Lean declarations**

- [`RC.Restricted.legal_iff`](Real/Restricted.lean#L22) · `Real/Restricted.lean:22` · Added
- [`RC.Restricted.class_iff`](Real/Restricted.lean#L41) · `Real/Restricted.lean:41` · Added
- [`RC.Restricted.equivalence`](Real/Restricted.lean#L47) · `Real/Restricted.lean:47` · Added
- [`RC.Restricted.append_compatible`](Real/Restricted.lean#L56) · `Real/Restricted.lean:56` · Added
- [`RC.Restricted.quotient_read`](Real/Restricted.lean#L64) · `Real/Restricted.lean:64` · Added
- [`RC.Capacity.observed_only`](Real/Capacity.lean#L117) · `Real/Capacity.lean:117` · Added

### Removing historical constraints without changing the feasible set

**Additional proof** · §3.4.4 (p. 30)

- **Result**  If the supremum of a deleted row’s left-hand side over the remaining feasible region is at most its right-hand side, the full feasible region and the set of optimizers for every objective remain unchanged.
- **Assumptions**  Use the same variables and features throughout. Extended real values accommodate empty and unbounded domains. An ordinary real supremum requires a nonempty set of values bounded above. When deleting several rows, test them against the common domain defined by the retained constraints.
- **Proof**  First prove that the supremum condition is equivalent to pointwise implication. Then prove both set inclusions. This result does not yield a globally smallest constraint set, a fixed width, or a polynomial-time compression algorithm.

**Key Lean declarations**

- [`RC.SupRow.upper_iff`](Real/SupRow.lean#L17) · `Real/SupRow.lean:17` · Added
- [`RC.SupRow.real_iff`](Real/SupRow.lean#L25) · `Real/SupRow.lean:25` · Added
- [`RC.SupRow.delete_iff`](Real/SupRow.lean#L38) · `Real/SupRow.lean:38` · Added
- [`RC.SupRow.linear_row`](Real/SupRow.lean#L48) · `Real/SupRow.lean:48` · Added
- [`RC.SupRow.simultaneous`](Real/SupRow.lean#L58) · `Real/SupRow.lean:58` · Added
- [`RC.Optimization.prune_iff`](Real/Optimization.lean#L153) · `Real/Optimization.lean:153` · Retained
- [`RC.Optimization.prune_minimizers`](Real/Optimization.lean#L173) · `Real/Optimization.lean:173` · Retained

### Scope of verification for Algorithm 1

**Scope review** · §3.5.3 (p. 31)

- **Result**  The individual components have correctness proofs for their respective tasks. There is no proof of termination for the entire system in either a static or an asynchronous implementation.
- **Assumptions**  For each candidate structure, recheck new and prior behavior, the domain of the solver, actual feedback, and state alignment at commit time. Record budget exhaustion, an undecided result, and certified infeasibility separately.
- **Scope of the proof**  The proofs cover fixed branches, feedback consistency, local convergence, certificates from outer relaxations, and the recurrence under state alignment. The algorithm can still expand the search domain and try again. These results give no guarantee of complete discovery for arbitrary continuous models or of polynomial running time.

**Key Lean declarations**

- [`RC.InverseLink.margin_execution`](Real/InverseLink.lean#L338) · `Real/InverseLink.lean:338` · Retained
- [`RC.LocalLink.Window.rollout_convergence`](Real/LocalLink.lean#L175) · `Real/LocalLink.lean:175` · Retained
- [`RC.RepairLink.necessary_edit`](Real/RepairLink.lean#L87) · `Real/RepairLink.lean:87` · Retained
- [`RC.StableReadout.closed_loop`](Real/StableReadout.lean#L56) · `Real/StableReadout.lean:56` · Retained
- [`RC.ErrorBounds.edited`](Real/ErrorBounds.lean#L117) · `Real/ErrorBounds.lean:117` · Added

## Computational protocols, counterexamples, and limits of learning

### Tape and output encodings and the halting protocol for a Turing machine

**Independent construction** · §4.4.6 (p. 42)

- **Result**  Each side of the tape uses a single rational coordinate. Symbols are numbered from $0$ through $m$, with $0$ denoting a blank. Pushing symbol $a$ onto a stack encoded by $x$ gives $(4a+x)/(4m+4)$. The intervals for adjacent admissible leading digits are separated by gaps.
- **Assumptions**  The control table and tape alphabet are finite. Rational encodings may vary in bit length. The two binary symbols are distinct from the blank. A valid encoding loads the input into the initial state. At halting, the readout takes the current cell and the tape to its right, and the output can be decoded in finitely many steps.
- **Proof**  Prove that trailing blanks leave the encoding unchanged and that popping the stack and detecting the leading digit are exact. Four successive layers prepare the tests, select the rule and candidates, apply the gates, and aggregate the results. They are combined into a single shared matrix. The machine may halt at tick $0$. If it never halts, no designated observation tick produces output.

**Key Lean declarations**

- [`RC.TapeCode.extends_blank`](Real/TapeCode.lean#L32) · `Real/TapeCode.lean:32` · Added
- [`RC.TapeCode.box`](Real/TapeCode.lean#L40) · `Real/TapeCode.lean:40` · Added
- [`RC.TapeCode.cons`](Real/TapeCode.lean#L56) · `Real/TapeCode.lean:56` · Added
- [`RC.TapeCode.pop`](Real/TapeCode.lean#L67) · `Real/TapeCode.lean:67` · Added
- [`RC.TapeCode.read_digit`](Real/TapeCode.lean#L78) · `Real/TapeCode.lean:78` · Added
- [`RC.TapeCode.injective`](Real/TapeCode.lean#L94) · `Real/TapeCode.lean:94` · Added
- [`RC.TapeLayers.detect_top`](Real/TapeLayers.lean#L115) · `Real/TapeLayers.lean:115` · Added
- [`RC.TapeLayers.exactly_one`](Real/TapeLayers.lean#L120) · `Real/TapeLayers.lean:120` · Added
- [`RC.TapeLayers.mask`](Real/TapeLayers.lean#L150) · `Real/TapeLayers.lean:150` · Added
- [`RC.TapeLayers.four`](Real/TapeLayers.lean#L164) · `Real/TapeLayers.lean:164` · Added
- [`RC.Universal.fires_iff`](Real/Universal.lean#L84) · `Real/Universal.lean:84` · Added
- [`RC.Universal.terminal`](Real/Universal.lean#L111) · `Real/Universal.lean:111` · Added
- [`RC.Universal.reach_iff`](Real/Universal.lean#L126) · `Real/Universal.lean:126` · Added
- [`RC.BinaryIO.decoding`](Real/BinaryIO.lean#L30) · `Real/BinaryIO.lean:30` · Added
- [`RC.BinaryIO.distinct`](Real/BinaryIO.lean#L53) · `Real/BinaryIO.lean:53` · Added
- [`RC.BinaryIO.aligned`](Real/BinaryIO.lean#L69) · `Real/BinaryIO.lean:69` · Added

### Reverse simulation uniform in the input and tick number

**Additional proof** · §4.4.6 (p. 42)

- **Result**  For any given finite-dimensional rational RC, a single primitive recursive program takes both the input and the tick number as arguments, computes the state at any tick of the full trajectory, and decides threshold tests for rational quadratic distances.
- **Assumptions**  The initial state and time-dependent inputs have primitive recursive rational encodings. The matrices $W$, $E$, and $B$ are fixed and rational, and the center, precision, and threshold are rational. An external computable process can supply more general computable inputs and protocols one tick at a time.
- **Proof**  Represent rational numbers by triples of natural numbers and verify addition, multiplication, comparison, clipping, and finite summation. Assemble the coordinate encodings into vectors and use primitive recursion on time. The construction does not compile arbitrary external protocols into explicit Turing machine instruction tables.

**Key Lean declarations**

- [`RC.Effective.constant`](Real/Effective.lean#L16) · `Real/Effective.lean:16` · Added
- [`RC.Effective.Represents.add`](Real/Effective.lean#L23) · `Real/Effective.lean:23` · Added
- [`RC.Effective.Represents.mul`](Real/Effective.lean#L39) · `Real/Effective.lean:39` · Added
- [`RC.Effective.Represents.le`](Real/Effective.lean#L51) · `Real/Effective.lean:51` · Added
- [`RC.Effective.Represents.clipped`](Real/Effective.lean#L78) · `Real/Effective.lean:78` · Added
- [`RC.Effective.full_step`](Real/Effective.lean#L101) · `Real/Effective.lean:101` · Added
- [`RC.Effective.finite_steps`](Real/Effective.lean#L124) · `Real/Effective.lean:124` · Added
- [`RC.Effective.assemble`](Real/Iteration.lean#L22) · `Real/Iteration.lean:22` · Added
- [`RC.Effective.uniform_time`](Real/Iteration.lean#L37) · `Real/Iteration.lean:37` · Added
- [`RC.Effective.uniform_threshold`](Real/Iteration.lean#L63) · `Real/Iteration.lean:63` · Added

### A merger can be impossible even without direct distinguishing evidence

**Counterexample** · §4.5.2 (p. 43)

- **Result**  The original manuscript stated that “identical known answers allow states to be shared.” This is false if read as a sufficient condition for merging. The revised manuscript treats such agreement as grounds for proposing a merger and requires a joint consistency check.
- **Assumptions**  Consider only the consistent observed final answers $F(\varepsilon)=F(a)=0$ and $F(aaa)=1$. No pair of observed words $v$ and $av$ has different labels. Here $0$ and $1$ are simply two behavior labels.
- **Proof**  If $\varepsilon$ and $a$ reached the same state, reading $a$ would produce a self-loop at the root, forcing the answer to $aaa$ to be $0$ as well. Three lemmas establish, respectively, the absence of a direct distinguishing witness, the impossibility of the merger in any consistent machine, and the existence of a consistent machine.

**Key Lean declarations**

- [`RC.Restricted.no_direct_witness`](Real/Restricted.lean#L88) · `Real/Restricted.lean:88` · Added
- [`RC.Restricted.merge_impossible`](Real/Restricted.lean#L101) · `Real/Restricted.lean:101` · Added
- [`RC.Restricted.sample_realizable`](Real/Restricted.lean#L116) · `Real/Restricted.lean:116` · Added

### Identification from the five final answers in the main paper

**Additional proof** · §4.5.4 (p. 44)

- **Result**  The five observations already given in the main paper suffice to determine behavior on every input word among models with at most two states.
- **Assumptions**  Both the input alphabet and the label set are binary. All five final answers and the capacity bound must be retained together. No uniqueness claim is made for larger capacities.
- **Proof**  Exhibit a machine that satisfies the supervision. Use the distinct labels to establish a lower bound on the number of states, show that the five observations force every transition, and extend the result by induction to words of arbitrary length.

**Key Lean declarations**

- [`RC.Restricted.five_possible`](Real/Restricted.lean#L138) · `Real/Restricted.lean:138` · Added
- [`RC.Restricted.minimum_two`](Real/Restricted.lean#L142) · `Real/Restricted.lean:142` · Added
- [`RC.Restricted.five_transitions`](Real/Restricted.lean#L158) · `Real/Restricted.lean:158` · Added
- [`RC.Restricted.five_identify`](Real/Restricted.lean#L189) · `Real/Restricted.lean:189` · Added

### The dynamic null space and shared corrections across tasks

**Cross-checked** · §4.6.2 (p. 45) · §4.7.1 (p. 46)

- **Result**  For specified suffixes from prior tasks, outputs are preserved if and only if the direction lies in the intersection of the corresponding observation kernels. Under the common prefix and suffix conditions, a single redirection can correct several tasks simultaneously.
- **Assumptions**  The kernel condition uses the suffix operators of the original machine. If a new path may traverse the modified edge more than once, also use the exact difference across multiple ticks. Extension to multiple tasks requires shared conditions on reaching the source and on the targets.
- **Proof**  First represent states and outputs in one-hot coordinates. Then express the conditions for a shared redirection in terms of suffix responses. A single successful correction does not suffice to identify a common correction for all unknown tasks.

**Key Lean declarations**

- [`RC.Kernel.suffix_hot`](Real/Kernel.lean#L47) · `Real/Kernel.lean:47` · Retained
- [`RC.Kernel.observe_hot`](Real/Kernel.lean#L63) · `Real/Kernel.lean:63` · Retained
- [`RC.Kernel.protected_iff`](Real/Kernel.lean#L73) · `Real/Kernel.lean:73` · Retained
- [`RC.Kernel.invisible_iff`](Real/Kernel.lean#L79) · `Real/Kernel.lean:79` · Retained
- [`RC.Difference.multiple_tasks`](RC/Difference.lean#L232) · `RC/Difference.lean:232` · Retained
- [`RC.Difference.equal_length_tasks`](RC/Difference.lean#L246) · `RC/Difference.lean:246` · Retained
- [`RC.Online.Change.shared_paths`](RC/Transfer.lean#L50) · `RC/Transfer.lean:50` · Retained
- [`RC.Online.Change.shared_correction`](RC/Transfer.lean#L80) · `RC/Transfer.lean:80` · Retained
- [`RC.Online.choose_iff_least`](RC/Transfer.lean#L133) · `RC/Transfer.lean:133` · Retained

### Distinguishing tests and sample savings from prior evidence

**Additional proof** · §4.7.4 (p. 47) · §4.7.6 (p. 48)

- **Result**  Given a known capacity bound, comparing all consistent machines on words of bounded length tests whether their behavior is determined over the entire domain. When the candidate count falls from $M_0$ to $M_1$, the sufficient sample size before rounding decreases by $\log(M_0/M_1)/\varepsilon$.
- **Assumptions**  The true model belongs to the candidate family. The sample savings assume a fixed model family, the same distribution, and independent new samples. The finite test compares predictions, so the true labels of the test words need not be known in advance.
- **Proof**  Use the distinguishing length bound to reduce agreement over the entire domain to a finite comparison. Then apply the same union bound to the retained family and subtract the two sufficient thresholds. This does not give the exact reduction in the number of samples actually needed.

**Key Lean declarations**

- [`RC.Observation.separates_iff`](Real/Observation.lean#L11) · `Real/Observation.lean:11` · Retained
- [`RC.Observation.probes_agree`](Real/Observation.lean#L29) · `Real/Observation.lean:29` · Retained
- [`RC.Observation.agreement_iff`](Real/Observation.lean#L50) · `Real/Observation.lean:50` · Retained
- [`RC.Observation.certified_physical`](Real/Observation.lean#L65) · `Real/Observation.lean:65` · Retained
- [`RC.Prior.saved_budget`](Real/Prior.lean#L66) · `Real/Prior.lean:66` · Added
- [`RC.Prior.pool_risk`](Real/Prior.lean#L80) · `Real/Prior.lean:80` · Added
- [`RC.Prior.old_evidence`](Real/Prior.lean#L93) · `Real/Prior.lean:93` · Added

### Bounds on node counts, correction rounds, and feedback coverage

**Additional proof** · §4.8.1 (p. 49) · §4.8.3 (p. 51)

- **Result**  Each stage uses at most $K+1$ physical nodes. The cumulative net increase beyond the root is at most $K-1$, and there are at most $mK(K-1)$ error-correction rounds after the initial setup. The total feedback required for coverage is the sum of the numbers of words at depths $0$ through $2K-2$.
- **Assumptions**  The true behavior requires a minimum of $K$ states, and $m$ is the alphabet size. The results on minimality at each stage and the number of errors assume the teaching order of Theorem 4.14.
- **Proof**  Count error records that cannot recur, then combine consistency with the distinguishing length bound to establish subsequent stability. Correction rounds and the total number of teacher responses are distinct counts. When $K$ is unknown, the bound does not provide an online stopping rule.

**Key Lean declarations**

- [`RC.Prior.capacity_monotone`](Real/Prior.lean#L120) · `Real/Prior.lean:120` · Added
- [`RC.Online.ticket_invariant`](RC/Bounds.lean#L39) · `RC/Bounds.lean:39` · Retained
- [`RC.Online.growth_and_errors`](RC/Bounds.lean#L86) · `RC/Bounds.lean:86` · Retained
- [`RC.Online.permanent`](RC/Bounds.lean#L110) · `RC/Bounds.lean:110` · Retained
- [`RC.Online.snapshot_size_bound`](RC/Snapshot.lean#L273) · `RC/Snapshot.lean:273` · Retained
- [`RC.Coverage.per_stage_nodes`](Real/Coverage.lean#L65) · `Real/Coverage.lean:65` · Retained
- [`RC.Coverage.physical_growth`](Real/Coverage.lean#L69) · `Real/Coverage.lean:69` · Retained
- [`RC.Coverage.total_corrections`](Real/Coverage.lean#L46) · `Real/Coverage.lean:46` · Retained
- [`RC.Coverage.geometric_count`](Real/Coverage.lean#L12) · `Real/Coverage.lean:12` · Retained
- [`RC.Coverage.exact_sample_count`](Real/Coverage.lean#L35) · `Real/Coverage.lean:35` · Retained

### State representations, commits across structures, and closed-loop behavior

**Additional proof** · §3.4.3 (p. 29) · §4.8.4–4.8.5 (pp. 52–53)

- **Result**  First advance the original system by one tick, then commit to a new system whose state type and dimension may change. The representation error acquires an additional alignment term $\zeta$. Exact commutation and zero alignment error imply exact preservation at every time.
- **Assumptions**  The old and new representations map into the same reference space, and the state remains in the corresponding admissible domain after the commit. Preserving behavior also requires either readout agreement or sufficient error margins for threshold, competition, and silence conditions.
- **Proof**  Bound the dynamical error and the jump at commit time separately, then propagate the error to the readout. In the exactly commuting case, induction gives the result directly without a contraction assumption. Retaining the values of only some old nodes does not guarantee preservation of the full behavior.

**Key Lean declarations**

- [`RC.Scope.transfer_invariant`](Real/Scope.lean#L52) · `Real/Scope.lean:52` · Retained
- [`RC.Execution.alignment_jump`](Real/Execution.lean#L40) · `Real/Execution.lean:40` · Retained
- [`RC.Execution.budget`](Real/Execution.lean#L47) · `Real/Execution.lean:47` · Retained
- [`RC.ErrorBounds.edited`](Real/ErrorBounds.lean#L117) · `Real/ErrorBounds.lean:117` · Added
- [`RC.ErrorBounds.exact_edited`](Real/ErrorBounds.lean#L148) · `Real/ErrorBounds.lean:148` · Added
- [`RC.StableReadout.decode`](Real/StableReadout.lean#L37) · `Real/StableReadout.lean:37` · Retained
- [`RC.StableReadout.closed_loop`](Real/StableReadout.lean#L56) · `Real/StableReadout.lean:56` · Retained

## Evaluation metrics in Chapter 5

### Paired forgetting rate and net change in accuracy

**Metric correction** · §5.1 (p. 55) · §5.3 (p. 57)

- **Result**  The original manuscript used $1-A_{\mathrm{after}}/A_{\mathrm{before}}$ for the paired forgetting rate. This expression measures the relative net decrease in accuracy on the old set. The paired forgetting rate is the fraction of initially correct trials that became incorrect. To obtain the relative net decrease, subtract from the paired forgetting rate the number of gains (incorrect to correct) divided by the number of initially correct trials. The two metrics coincide only when no initially incorrect trial becomes correct.
- **Assumptions**  Pair trials by the same initialization, question, and test order. Each initialization must have a positive number of initially correct trials. Compute the forgetting rate separately for each initialization, then average the rates with equal weights. Report initializations with zero denominators separately.
- **Verification**  In archive [R12], the independent target $H$ method lost none of its initially correct trials ($0/1246$), while accuracy on the old questions rose from 99.68% to 100%. The original formula gives approximately −0.32%, in conflict with the reported 0%. The revised manuscript uses the set difference between correct trials before and after the update for each initialization and retains the originally reported values. The timings in Section 5.3 come from the repeat measurements in [R13]. The machine verification covers the metric identities and the conditions under which the metrics vanish.

**Key Lean declarations**

- [`RC.Metrics.balance`](Metrics/Metrics.lean#L20) · `Metrics/Metrics.lean:20` · Added
- [`RC.Metrics.paired_bounds`](Metrics/Metrics.lean#L24) · `Metrics/Metrics.lean:24` · Added
- [`RC.Metrics.no_loss`](Metrics/Metrics.lean#L30) · `Metrics/Metrics.lean:30` · Added
- [`RC.Metrics.exact_difference`](Metrics/Metrics.lean#L35) · `Metrics/Metrics.lean:35` · Added
- [`RC.Metrics.same_metric_iff`](Metrics/Metrics.lean#L46) · `Metrics/Metrics.lean:46` · Added
- [`RC.Metrics.unchanged_iff`](Metrics/Metrics.lean#L52) · `Metrics/Metrics.lean:52` · Added
- [`RC.Metrics.equal_counts_can_forget`](Metrics/Metrics.lean#L58) · `Metrics/Metrics.lean:58` · Added
- [`RC.Metrics.mean_zero_iff`](Metrics/Metrics.lean#L68) · `Metrics/Metrics.lean:68` · Added

### What the experimental metrics establish

**Additional proof** · §5.1 (p. 55)

- **Result**  On a finite nonempty evaluation set, zero maximum absolute coordinate error is equivalent to exact realization of every coordinate. The exact-answer rate equals one if and only if the correct trials cover the entire set. For positive runtimes, speedup exceeds one if and only if the target implementation takes less time.
- **Assumptions**  A coordinate index may combine episode, tick, and node. A correct trial must satisfy both the complete-answer and stopping conditions, and the set of correct trials must be a subset of the evaluation set. The reference and target implementations use the same measurement protocol.
- **Proof**  The proofs use the maximum of a finite set, finite cardinalities, and division by positive numbers. These theorems do not verify the measured values, the fairness of hardware comparisons, or generalization of the experiments to arbitrary unseen tasks.

**Key Lean declarations**

- [`RC.Metrics.max_error_iff`](Metrics/Metrics.lean#L85) · `Metrics/Metrics.lean:85` · Added
- [`RC.Metrics.perfect_iff`](Metrics/Metrics.lean#L78) · `Metrics/Metrics.lean:78` · Added
- [`RC.Metrics.speed_iff`](Metrics/Metrics.lean#L97) · `Metrics/Metrics.lean:97` · Added
