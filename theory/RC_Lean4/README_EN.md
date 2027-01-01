[简体中文](README.md) · **English**

# Lean 4 project guide for ReceptorCore

*ReceptorCore: Joint Learning of States, Parameters, and Computational Structure* · December 31, 2026

[English main paper](../RC-joint-learning-EN.pdf) · [Theorems and source code](../README_EN.md#theorems-and-source-code) · [Manuscript verification checklist](MANUSCRIPT_CHECKLIST_EN.md) · [Offline review table](../coverage-EN.html) · [ReceptorCore home](../../README_EN.md)

To compare manuscript excerpts with definitions and proofs offline, [save the English review table](https://github.com/xiongbaozhao-gif/ReceptorCore/raw/refs/heads/main/theory/coverage-EN.html) as `coverage-EN.html` and open it in a browser that supports MathML.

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

For each numbered result, the checklist and offline review table give the first page in three editions. **English** refers to the current 64-page translation, **Chinese** to the 81-page revision, and **Original** to the 59-page PDF used for the review. Other entries give the pages of the relevant section headings in the English paper.

## Verification records

The [main project](transcripts/full/) contains 69 mathematical modules, including the aggregate import, and 723 explicit declarations. Chapter 5 has a separate [metrics module](Metrics/Metrics.lean) with its own [replay of 11 declarations](transcripts/metrics/). Together these cover 70 modules and 734 explicitly written theorems and lemmas, of which 715 are public and 19 are private.

The review retained all 472 declarations from the previous round, checked that the existing mathematical modules were byte-for-byte identical, and added 262 declarations. The proof modules occupy 11,393 lines, or 9,126 after removing comments, blank lines, and imports. This count includes definitions, statements, and proofs. It excludes verification scripts and dependencies.

The key declarations in each entry are a guide to the proof. The [complete declaration list](全部声明.tsv) records every explicit declaration and its check result. The [manuscript correspondence table](正文定位.tsv) gives the entry number, paragraph indices, theorem name, Lean file, starting line, and kernel record. Paragraph indices start at zero and count direct paragraphs of the DOCX body without expanding tables. Where earlier equation numbers and retained source names differ, follow the correspondence table. In [RC/Physical.lean](RC/Physical.lean), `D` denotes the reception modulation matrix called `B` in the paper. Teaching round $j$ corresponds to zero-based index $j-1$.

The complete declaration list is the snapshot supplied with the project. By default, [`verify_all.py`](verify_all.py) checks the main project and then the metrics module. It writes separate logs and current declaration lists in [`transcripts/full/`](transcripts/full/theorems.tsv) and [`transcripts/metrics/`](transcripts/metrics/theorems.tsv). Running [`verify.py`](verify.py) alone checks only the main project.

## Using the learner with ordered feedback

1. Call [`RC.Online.snapshotStart C y`](RC/Snapshot.lean#L193) with the final answer `y` for the empty string to initialize the table.
2. For each subsequent string `w` and its final answer `y`, call [`RC.Online.snapshotStep C P w y`](RC/Snapshot.lean#L198), where `P` is the current table.
3. Use [`RC.Online.unpack`](RC/Snapshot.lean#L93) to reconstruct the network from the table.

The theorem [`snapshot_exact`](RC/Snapshot.lean#L222) shows that at every stage the reconstructed network equals the training result defined by recursion. The theorem [`only_observed`](RC/Stream.lean#L128) shows that two ground-truth functions produce the same network if they agree on the inputs taught so far. The caller supplies the teaching protocol. The guarantees do not extend to out-of-order or noisy feedback.

## Environment and commands

The recorded verification used Linux on x86_64, Lean 4.19.0, and the prebuilt dependencies of mathlib4 v4.19.0. The scripts use the Python 3.9 or later standard library to launch processes, check manifests, and write logs. The Lean kernel checks the proofs. The records here come from the original verification run.

The scripts build the project from source in a fresh temporary directory on every run. They ignore any existing project `.olean` files. **A rerun overwrites the audit output for the selected mode.** To preserve the original logs, work in a separate copy of the project.

### Full verification

Run the commands from the Lean project root (`theory/RC_Lean4/`). If mathlib4 v4.19.0 and its cache are already available, substitute the root of that installation for `/path/to/mathlib4`.

```bash
python3 verify_all.py --mathlib /path/to/mathlib4 --jobs 3
```

To prepare the dependencies from scratch, use Elan and Git with a network connection. The original run used a local cache. The project does not bundle Lean, mathlib, or compiled artifacts.

```bash
elan toolchain install leanprover/lean4:v4.19.0
git clone --depth 1 --branch v4.19.0 https://github.com/leanprover-community/mathlib4.git ../mathlib4
(cd ../mathlib4 && lake exe cache get)
python3 verify_all.py --mathlib ../mathlib4 --jobs 3
```

The recorded run used `--jobs 3`. On a machine with less memory, use `--jobs 1`. The verifier treats compilation warnings as errors. A full run imports `Mathlib.Computability.PostTuringMachine` and `Mathlib.Computability.Primrec` among other modules. Use the complete cache for the matching version.

### Core only

Run `python3 verify.py --core` to check the core without mathlib. Running `lake build` alone also builds only the core. Neither command builds the extensions in [`Real/`](Real/).

## Reading the original records

Use the links in each row to compare the [main project](transcripts/full/) and [metrics](transcripts/metrics/) records.

| Main project | Metrics | What to check |
| --- | --- | --- |
| [PASS.txt](transcripts/full/PASS.txt) | [PASS.txt](transcripts/metrics/PASS.txt) | Generated only when all checks pass. It lists explicit theorems separately from declarations generated by Lean. |
| [build.log](transcripts/full/build.log) | [build.log](transcripts/metrics/build.log) | Build commands for the relevant modules. The main log includes the version, core build, and extension modules. The metrics run also has a [version log](transcripts/metrics/version.log). |
| [statements.log](transcripts/full/statements.log) | [statements.log](transcripts/metrics/statements.log) | Types of the main results, inductive invariants, and `#print axioms` output for selected theorems. |
| [kernel.log](transcripts/full/kernel.log) | [kernel.log](transcripts/metrics/kernel.log) | Lean kernel replay of each module with its original imports, including each theorem’s `KERNEL_OK` record and axiom dependencies. |
| [theorems.tsv](transcripts/full/theorems.tsv) | [theorems.tsv](transcripts/metrics/theorems.tsv) | One row per theorem, with source file, starting line, declaration name, full kernel name, and replay result. Open the table in a spreadsheet. |
| [SHA256SUMS](transcripts/full/SHA256SUMS) | [SHA256SUMS](transcripts/metrics/SHA256SUMS) | Checksums of the source files and scripts used for the run. |

To check the recorded file hashes, run these commands from the Lean project root.

```bash
sha256sum -c transcripts/full/SHA256SUMS
sha256sum -c transcripts/metrics/SHA256SUMS
```

### What the kernel replay checks

For each module, [`Replay.lean`](Replay.lean) reloads the direct dependencies and calls `Lean.Environment.replay` in a fresh environment with `trustLevel = 0`. It replays all logical declarations, including generated auxiliary theorems, and traces each theorem’s transitive axiom dependencies. Following the semantics of `Lean.Replay`, it excludes nonlogical compiler auxiliaries.

The project introduces no logical axioms. Its proofs depend only on `propext`, `Classical.choice`, and `Quot.sound`. Replay uses the same Lean kernel. The standard library and mathlib are loaded as installed dependencies. The verification did not recheck the full dependency libraries from source.
