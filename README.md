# Wavelets Connectivity Problem

[![Lean build](https://github.com/VjekoKovac/lean-wavelets/actions/workflows/lean.yml/badge.svg)](https://github.com/VjekoKovac/lean-wavelets/actions/workflows/lean.yml)

A Lean 4 formalization of both introductory theorems of *Wavelets Connectivity Problem*, manuscript of 26 December 2026.

**Paper and formalization authors**

Marcin Bownik, Gustavo Adolfo Garrigós Aniorte, Eugenio Hernández Rodríguez, Vjekoslav Kovač, Morten Nielsen, Ziemowit Rzeszotnik, Hrvoje Šikić, Fernando Soria de Diego, and Darrin Speegle.

[Reference statements](Challenge.lean) · [Proofs](Solution.lean) · [Mathematical guide](blueprints/proof.md) · [Verification](verification/README.md) · [Metadata](formalization.yaml)

## Theorems

Let $H=L^2(\mathbb R,dx;\mathbb C)$ and let $W$ consist of all $\psi\in H$ for which

$$
\big(2^{j/2}\psi(2^j x-k)\big)_{(j,k)\in\mathbb Z^2}
$$

is an orthonormal basis of $H$. Use the Plancherel transform with kernel $e^{-2\pi i x\xi}$. Define

$$
d_\psi(\xi)=\sum_{j=1}^\infty\sum_{k\in\mathbb Z}
\left|\widehat\psi\big(2^j(\xi+k)\big)\right|^2,\qquad
W_d= \{ \psi\in W : d_\psi=d\text{ almost everywhere} \}.
$$

1. **Theorem 1** — $W$ is path connected in the $L^2$ norm.
2. **Theorem 2** — For every $d:\mathbb R\to[0,\infty]$ with $W_d\ne\varnothing$, the set $W_d$ is path connected in the $L^2$ norm.

The level set is taken up to equality almost everywhere on the whole line. An occurring $d$ is finite and integer-valued almost everywhere. It may be unbounded. Both statements concern all complex orthonormal wavelets.

```lean
theorem connectivity : IsPathConnected W

theorem fixed_dimension_connectivity (d : ℝ → ℝ≥0∞) (hd : (Wd d).Nonempty) :
    IsPathConnected (Wd d)
```

Both declarations are in the `Wavelets` namespace. [Supplement.lean](Supplement.lean) gives arbitrary-pair formulations, the consistency identity, the MSF characterization, stationarity for MSF inputs, and a path to a wavelet with Fourier transform equal to an indicator.

## Proof structure

1. [Core spaces and dimension](blueprints/proof.md). Pass to frequency variables by Plancherel. Identify the prescribed dimension with the rank of the negative-scale core fibers using local Parseval averages and a trace identity.
2. [Moving the fibers](blueprints/fibers.md). Apply the absolute-sinc powers to a core and its one-dimensional extension. Track the normalized detail through the limit. Reconstruct the wavelet at every time. The limiting Fourier modulus is the indicator of a wavelet set.
3. [Connecting the MSF endpoints](blueprints/bridges.md). Exchange pieces within a dimension class. A separate orbit argument connects arbitrary classes. Lift set paths to norm-continuous wavelet paths with the prescribed endpoint phases.
4. [Assembly](Solution.lean). Concatenate paths, using a Shannon wavelet for nonemptiness and the fixed-dimension bridge when $d$ is prescribed.

The guide records assumptions, constants, exceptional sets, and how the proofs differ from the paper. The optional Schwartz regularity remark and some general background results are outside the two targets.

## Build and verification

Use Lean **4.35.0** and the checked-in Lake manifest. The ordinary build and reports need Lean, Git, Bash and Python 3. The final comparison needs a Linux host with working Bubblewrap.

```bash
bash scripts/fetch_cache.sh
lake build
lake env lean Axioms.lean > current-axioms.txt
python3 scripts/audit.py current-axioms.txt
lake env lean Supplement.lean
bash scripts/compare.sh
```

[Challenge.lean](Challenge.lean) imports only Mathlib. Its two deliberate reference proof holes explain both build warnings. [Solution.lean](Solution.lean) imports [Wavelets.lean](Wavelets.lean), whose proof graph is separate from the reference. The [axiom reports](verification/axioms.txt) for both targets contain exactly `propext`, `Classical.choice` and `Quot.sound`. [Comparator](comparator.json) checks both statements and allows only those three axioms.

The [local verification record](verification/README.md) includes the clean build, actual outputs, export hashes, metadata checks and the failure to launch a nested Bubblewrap sandbox on the development host. Local Comparator accepted the proofs with process isolation disabled. The GitHub workflow keeps the sandbox enabled.

## GitHub and Palomar

The [Lean build workflow](.github/workflows/lean.yml) runs on every push, on pull requests and on manual dispatch. The first push of the commit containing this workflow triggers the build when Actions is enabled. Its artifact includes the checked commit, version information and logs.

The [Palomar mechanical preflight](.github/workflows/palomar.yml) is a separate manual action for a public repository. Select the applicable authorization relationship when running it. This advisory check does not submit the project.

For [Palomar](https://palomar-registry.org/) use the exact 40-character revision reported by `git rev-parse HEAD` and the following settings.

| Field | Value |
|---|---|
| Repository | `VjekoKovac/lean-wavelets` |
| Project path | repository root |
| Comparator configuration | `comparator.json` |
| Metadata | `formalization.yaml` |
| Challenge and solution modules | `Challenge` and `Solution` |
| Results, in order | `Wavelets.connectivity` and `Wavelets.fixed_dimension_connectivity` |

The [automation record](automation/provenance.md) distinguishes the mathematical source from the Lean work and links the independent AI reviews. The local verification makes no claim of human review or registry acceptance.

## License and attribution

[Apache License 2.0](LICENSE). See [NOTICE](NOTICE) for adapted Tau Ceti code and verification infrastructure. The source manuscript is identified by its digest in the automation record.
