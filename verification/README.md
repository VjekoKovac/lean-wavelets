# Verification record

The two targets are `Wavelets.connectivity` and `Wavelets.fixed_dimension_connectivity`. Local checks used Lean 4.35.0 on x86-64 Linux. The [version log](versions.txt) records the Lean commit, Lake version, dependency revisions and SHA-256 digests of the checker programs. The manifest pins Mathlib to `56a005855ea17e0b0958f73ec801ae140b0a1679`.

## Evidence

| Check | Local outcome |
|---|---|
| Clean build | [Passed](build.txt). The only warnings are the two reference holes. |
| Second build comparison | [Passed](rebuild.txt). All 57 public and 57 private project objects, both axiom reports, and 62 source or configuration inputs agreed byte for byte. |
| Main declaration types and axioms | [23 reports](axioms.txt) including both targets. Each reports exactly `propext`, `Classical.choice` and `Quot.sound`. |
| Supplementary theorems | [Nine reports](supplement.txt) with the same three dependencies. They are outside the two Comparator targets. |
| Normal sandbox launch | [Failed](sandbox.txt) before comparison. Bubblewrap could not create the mount point at `/root` on the read-only filesystem. |
| Lean Comparator | [Accepted both](comparator.txt) with the default kernel, using the locally authored project with the sandbox disabled. |
| Extended Comparator replay | [All six accepted](paranoid.txt) on the same pair of [exports](exports.sha256). Lean paranoid, lean4lean, NanoDa, con-leche, con-ron and the Lean default kernel all returned success. |
| Export inventory | [Theorem and axiom names](inventory.txt) and [fresh export comparison](reexport.txt). The reference uses `sorryAx`. The proof export does not contain it. |
| Supplementary audit | [Source and axiom checks](audit.txt) and [consistency of saved reports](outputs.txt). |
| Metadata | [v0.4 schema](schema.txt) and [selected Palomar checks](metadata.txt) passed. |
| Workflows | [Local checks](workflow.txt) passed. [Action references](action-pins.txt) resolved to the pinned files. |

## Reference and proof separation

[Challenge.lean](../Challenge.lean) is a self-contained reference over three Mathlib imports. The two `sorry` placeholders supply only the statements for comparison. [Solution.lean](../Solution.lean) has a separate import graph starting with [Wavelets.lean](../Wavelets.lean). Neither reference placeholder is available to the solution. The proof-side definitions are in [Wavelets/Definitions.lean](../Wavelets/Definitions.lean).

The [reference review](../reviews/statement.md) concerns the mathematical meaning of the TeX and Lean. The Comparator check concerns the exported Lean statements, their definitions and the proofs. It checks the solution against the three explicitly permitted axioms. The local source scan also checks for commonly used trust-sensitive constructs. It is supplementary. The proofs use no native execution oracle, unproved custom axiom or admitted lemma.

## Reproduction on Linux

Run from the root of a fresh checkout. Install the toolchain named in [lean-toolchain](../lean-toolchain) and a working Bubblewrap for the last two commands. The extended replay is optional for routine builds.

```bash
export LEAN_NUM_THREADS=2
lean --version
lake --version
bash scripts/fetch_cache.sh
lake build
lake env lean Axioms.lean > current-axioms.txt
python3 scripts/audit.py current-axioms.txt
lake env lean Supplement.lean
bash scripts/compare.sh
lake comparator --config=comparator.json --paranoid
```

The local development build used three Lean threads. A second checkout of the staged Lean sources and configuration, prepared with `git checkout-index`, started with an empty project build directory. It reused only the dependency directory at the manifest revisions. The second build used two threads. The commands `lake build`, `lake env lean Axioms.lean` and `lake env lean Supplement.lean` produced the recorded build and reports. The log files include the process exit codes. To compare two completed builds use `python3 scripts/check_rebuild.py PATH_TO_SECOND_CHECKOUT`.

## Local isolation limitation

The standard `bash scripts/compare.sh` attempt was blocked by the nested sandbox environment. For these reviewed local sources the following commands were executed. **Disabling the sandbox removes isolation of the build, exporter and checkers. Do not run these commands on untrusted input.** The GitHub workflow uses the standard sandbox and has no fallback that disables it.

```bash
lake comparator --config=comparator.json --inadvisably-no-sandbox
lake comparator --config=comparator.json --inadvisably-no-sandbox --paranoid \
  --challenge-from-export=/tmp/wavelet_challenge.ndjson \
  --solution-from-export=/tmp/wavelet_solution.ndjson
```

The first command built and exported the two modules, compared the named targets, checked the axiom allowlist and replayed the solution with Lean's default kernel. Its two temporary export files were retained locally using hard links for the extended replay. The second command reuses those same files. It does not constitute a separate generation of the statements. Their digests are recorded in [exports.sha256](exports.sha256). The large temporary files are omitted from Git. The ordinary `--paranoid` command above regenerates the exports from source.

For the additional inventory, [scripts/inspect_exports.py](../scripts/inspect_exports.py) reads the names of the exported axioms and target declarations. To reproduce it after building a trusted checkout, run `bash scripts/compare_exports.sh`. This calls the pinned `leanexport` with the same target list as Comparator, saves the two files in `verification-output/` and prints their hashes and axiom inventories. This script uses no sandbox and performs no kernel check. The clean-build comparison used `cmp` on each original and fresh export. Both pairs agreed byte for byte.

## Numerical statements

No sampling, floating-point bound or external numerical certificate is used. Inequalities and integer manipulations use kernel-checked proof terms from tactics including `norm_num`, `positivity`, `linarith`, `nlinarith`, `omega` and `ring`. For example

- [Shannon](../Wavelets/Shannon.lean) handles the half-open endpoints $-1,-1/2,1/2,1$ and integer powers of two.
- [FiniteDensity](../Wavelets/FiniteDensity.lean) proves the comparison bound with coefficient $2$ and uses an approximation tolerance $\|g\|/4$.
- [FinitePath](../Wavelets/FinitePath.lean) bounds the squared distance between unit vectors by $4$.
- [Bridge](../Wavelets/Bridge.lean) gives $\|\gamma(t)-\gamma(s)\|_2^2\le |E_t\triangle E_s|+\pi^2(t-s)^2$ for the lifted path, with $\pi$ treated exactly.

## Metadata, workflows and integrity

The metadata script uses [PalomarSubmission at commit e6254ae](https://github.com/PalomarRegistry/PalomarSubmission/tree/e6254aed82dfc3bace3b4a7109c2c29a1cca56e8). [Its header](../scripts/check_metadata.py) gives the clone and requirements commands. Run it after fetching the Lake packages. The [schema](https://raw.githubusercontent.com/mathlib-initiative/formalization.yaml/99c678e569c7c4c0772db297c5ddd5e4c9b6322e/schema/v0.4.schema.json) was downloaded to `../schema4-pinned.json` and checked with the Python command in [schema.txt](schema.txt).

```bash
python3 scripts/check_metadata.py ../PalomarSubmission
actionlint .github/workflows/lean.yml .github/workflows/palomar.yml
bash -n scripts/compare.sh
bash -n scripts/fetch_cache.sh
python3 scripts/check_outputs.py
sha256sum --check verification/inputs.sha256
```

The consistency script inspects the reports committed here. The checksum list covers the tracked files other than the list itself. The Git commit also binds file modes and paths. The local workflow check included a cache fetch, parsing the push, pull-request and manual triggers, and comparing the preflight pins. No external job was dispatched.

The independent reviews are AI reviews. The local record does not establish human review, a sandboxed replay, a run on GitHub Actions, a complete Palomar preflight, license detection, Verso rendering, editorial approval, submission or registration.
