[简体中文](README.md) · **English**

# Joint learning in ReceptorCore

**[English main paper](RC-joint-learning-EN.pdf)** · [Chinese main paper](RC-joint-learning.pdf) · [ReceptorCore home](../README_EN.md)

Given a correct answer, which internal state trajectories can produce it? Can one set of connection weights work across several episodes? If the requirements conflict, how can we tell which connections to change?

Chapter 2 defines the states and firing rules. Chapter 3 covers the search for target trajectories, the joint inverse problem across ticks, and structural changes. Chapter 4 gives the conditions under which the results hold. Chapter 5 reports the experiments.

## Reading guide

| Question | English start page | Chinese start page | Related material |
| --- | ---: | ---: | --- |
| How do inputs change the state, and when does the network emit an output? | 6 | 7 | Appendix A |
| How can behavioral requirements determine target trajectories and shared parameters? | 15 | 19 | Appendices B and C |
| How can we locate a conflict and choose a structural change? | 24 | 30 | Appendix D |
| When can RC realize a computation, generalize, and continue learning? | 33 | 41 | Appendices E and F · [Theorem index](#theorems-and-source-code) |
| How do the experiments test these conditions? | 55 | 69 | The EMG application in §5.8 starts on p. 60 in English and p. 76 in Chinese. |

## Theorems and source code

[Mathematical Proofs and Supplementary Material](appendix-EN.pdf) · [Chinese appendix](appendix.pdf) · [Manuscript verification checklist](RC_Lean4/MANUSCRIPT_CHECKLIST_EN.md) · [Lean 4 project guide](RC_Lean4/README_EN.md) · [Offline review table](coverage-EN.html)

The English paper (64 pages) translates the Chinese revision of December 31, 2026 (81 pages), which incorporates the formal proof review. Both editions use the same section, equation, theorem, figure, and table numbers. The **original** page numbers in the verification records refer to the earlier 59-page LaTeX manuscript.

Select a result number to see its assumptions and proof in the checklist. The last column links to one relevant Lean declaration. A proof may span several modules. The [full correspondence table](RC_Lean4/正文定位.tsv) lists all the mappings.

| Result | Statement | English p. | Chinese p. | Original p. | Lean declaration |
| --- | --- | ---: | ---: | ---: | --- |
| [Theorem 4.1](RC_Lean4/MANUSCRIPT_CHECKLIST_EN.md#theorem-41-exact-realization-of-fixed-target-trajectories) | Exact realization of fixed target trajectories | 33 | 42 | 32 | [`exact_trajectory`](RC_Lean4/Real/Trajectory.lean#L115) |
| [Theorem 4.2](RC_Lean4/MANUSCRIPT_CHECKLIST_EN.md#theorem-42-a-local-feasibility-criterion-for-autonomous-target-search) | A local feasibility criterion for autonomous target search | 35 | 45 | 34 | [`equation_4_1`](RC_Lean4/Real/Separation.lean#L189) |
| [Theorem 4.3](RC_Lean4/MANUSCRIPT_CHECKLIST_EN.md#theorem-43-local-quadratic-convergence-of-the-residual-under-minimum-norm-joint-corrections) | Local quadratic convergence of the residual under minimum-norm joint corrections | 36 | 46 | 35 | [`minimum_iteration`](RC_Lean4/Real/Convergence.lean#L295) |
| [Theorem 4.4](RC_Lean4/MANUSCRIPT_CHECKLIST_EN.md#theorem-44-linear-infeasibility-certificate) | Linear infeasibility certificate | 37 | 48 | 36 | [`equation_4_2`](RC_Lean4/Real/FarkasFull.lean#L204) |
| [Theorem 4.5](RC_Lean4/MANUSCRIPT_CHECKLIST_EN.md#theorem-45-a-necessary-cut-for-structural-repair) | A necessary cut for structural repair | 38 | 48 | 36 | [`repair_cut`](RC_Lean4/Real/Certificate.lean#L52) |
| [Theorem 4.6](RC_Lean4/MANUSCRIPT_CHECKLIST_EN.md#theorem-46-minimum-number-of-behavioral-states) | Minimum number of behavioral states | 39 | 50 | 37 | [`quotient_minimal`](RC_Lean4/RC/Generalization.lean#L112) |
| [Theorem 4.7](RC_Lean4/MANUSCRIPT_CHECKLIST_EN.md#theorem-47-a-unified-realization-of-finite-state-computation) | A unified realization of finite-state computation | 40 | 51 | 38 | [`theorem_4_7`](RC_Lean4/Real/BatchPhysical.lean#L128) |
| [Corollary 4.1](RC_Lean4/MANUSCRIPT_CHECKLIST_EN.md#corollary-41-exact-realization-of-a-finite-set-of-consistent-episodes) | Exact realization of a finite set of consistent episodes | 41 | 53 | 39 | [`corollary_4_1`](RC_Lean4/Real/BatchPhysical.lean#L190) |
| [Theorem 4.8](RC_Lean4/MANUSCRIPT_CHECKLIST_EN.md#theorem-48-universal-computational-expressiveness) | Universal computational expressiveness | 42 | 53 | 40 | [`theorem_4_8`](RC_Lean4/Real/Universal.lean#L173) |
| [Theorem 4.9](RC_Lean4/MANUSCRIPT_CHECKLIST_EN.md#theorem-49-solving-jointly-for-shared-states-from-finitely-many-episodes) | Solving jointly for shared states from finitely many episodes | 43 | 56 | 41 | [`theorem_4_9`](RC_Lean4/Real/Capacity.lean#L108) |
| [Theorem 4.10](RC_Lean4/MANUSCRIPT_CHECKLIST_EN.md#theorem-410-exact-correction-of-a-shared-transition-across-ticks) | Exact correction of a shared transition across ticks | 45 | 58 | 43 | [`local_inverse`](RC_Lean4/RC/Difference.lean#L347) |
| [Theorem 4.11](RC_Lean4/MANUSCRIPT_CHECKLIST_EN.md#theorem-411-finite-distinguishing-length) | Finite distinguishing length | 46 | 60 | 44 | [`distinguishing_bound`](RC_Lean4/RC/Generalization.lean#L228) |
| [Theorem 4.12](RC_Lean4/MANUSCRIPT_CHECKLIST_EN.md#theorem-412-generalization-to-all-lengths-under-final-answer-supervision) | Generalization to all lengths under final-answer supervision | 47 | 60 | 44 | [`theorem_4_12`](RC_Lean4/Real/BatchPhysical.lean#L279) |
| [Theorem 4.13](RC_Lean4/MANUSCRIPT_CHECKLIST_EN.md#theorem-413-a-generalization-risk-bound-for-a-finite-family-of-shared-models) | A generalization risk bound for a finite family of shared models | 48 | 61 | 45 | [`theorem_4_13`](RC_Lean4/Real/Prior.lean#L45) |
| [Theorem 4.14](RC_Lean4/MANUSCRIPT_CHECKLIST_EN.md#theorem-414-continual-learning-with-ordered-feedback-on-final-answers) | Continual learning with ordered feedback on final answers | 49 | 63 | 46 | [`no_forgetting`](RC_Lean4/RC/Deployment.lean#L63) |
| [Theorem 4.15](RC_Lean4/MANUSCRIPT_CHECKLIST_EN.md#theorem-415-approximate-continuous-realization-and-control-of-behavioral-error) | Approximate continuous realization and control of behavioral error | 52 | 67 | 48 | [`theorem_4_15`](RC_Lean4/Real/ErrorBounds.lean#L89) |

## How to check a proof

The [manuscript verification checklist](RC_Lean4/MANUSCRIPT_CHECKLIST_EN.md) explains the assumptions and scope of each result. Save [the English offline review table](https://github.com/xiongbaozhao-gif/ReceptorCore/raw/refs/heads/main/theory/coverage-EN.html) as `coverage-EN.html` and open it in a browser. Expand an entry to compare the original and revised passages, where available, with Lean definitions, statements, and proofs. The [project guide](RC_Lean4/README_EN.md) describes the verification environment and commands.

The original Lean 4.19.0 records cover [723 explicit declarations in the main project](RC_Lean4/transcripts/full/PASS.txt) and [11 in the evaluation metrics module](RC_Lean4/transcripts/metrics/PASS.txt). For this release, we compared the source files, checksum manifests, and existing kernel records. We did not rerun Lean or the training experiments.

Each proof depends on its hypotheses. For example, the construction in Theorem 4.8 requires exact rational arithmetic and permits the representation length to grow. Theorem 4.14 requires a common starting state and complete feedback in a specified order. Kernel checks apply to the formal statements. They do not validate the experimental data or establish global completeness or a polynomial running time for general structure search.

## Edition notes

- The paper retains the chapter and equation numbering of the revised manuscript. The public Chinese PDF sets a sequence of inequalities in the proof of Theorem 4.15 on one line, preserving each step.
- The separate mathematical appendix cited in the paper is dated December 29, 2026. It contains Appendices A–F and Supplements S1–S2. The Chinese original (59 pages) and its English translation (69 pages) use the same equation and theorem numbers. For later revisions, consult the revised paper and the corresponding formal statements.
- Each edition of the paper links to its appendix in the same language. Return links in each appendix open the corresponding paper at the first page. The titles of unpublished research records remain in the bibliography, with private library links removed. The content credentials attached to the Chinese appendix apply only to the original file.
- The [December 29, 2026 manuscript](archive/RC循环动力系统学习理论_科学问题导向重构版.pdf) is archived. Please cite the December 31 revision linked at the top of this page.
