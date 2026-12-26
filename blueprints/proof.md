# The two connectivity theorems

This is a guide to the proofs in [Solution.lean](../Solution.lean). Line references refer to the active source of *Wavelets Connectivity Problem*, dated 26 December 2026. The [finite-dimensional argument](fibers.md) and [paths between wavelet sets](bridges.md) have separate detailed guides.

## Statements and conventions

Let $H=L^2(\mathbb R,dx;\mathbb C)$, with functions identified almost everywhere and distance $\|f-g\|_2$. The following table compares the manuscript with [Challenge.lean](../Challenge.lean) and the independently compiled [proof definitions](../Wavelets/Definitions.lean).

| Source | Mathematical requirement | Encoding |
|---|---|---|
| Lines 75–90 | $Tf(x)=f(x-1)$ and $Df(x)=\sqrt2 f(2x)$. All $j,k\in\mathbb Z$ are allowed. | `H` and `W`. At each index the representative agrees almost everywhere with $\sqrt{2^j}\,\psi(2^jx-k)$. |
| Lines 86–90 | The entire family is orthonormal and has dense linear span in $H$. | `HilbertBasis (ℤ × ℤ) ℂ H`. The index set includes negative dilations. |
| Lines 130–132 | Fourier kernel $\exp(-2\pi i x\xi)$, extended to $L^2$. | Mathlib's `Lp.fourierTransformₗᵢ ℝ ℂ`. |
| Lines 147–154 | Positive scales begin at $1$. All integer translates are included within the dilation. | `dimension`, using $j=n+1$ for $n\in\mathbb N$ starting at zero. |
| Lines 110–112 | The full set $W$ is path connected in the norm topology. | `Wavelets.connectivity : IsPathConnected W`. Nonemptiness is proved. |
| Lines 203–207 | For each occurring $d$, the level set $W_d$ is path connected in the same topology. | `Wavelets.fixed_dimension_connectivity`. Its only hypothesis is `(Wd d).Nonempty`. |

Explicitly, the dimension and level set are

$$
d_\psi(\xi)=\sum_{j=1}^\infty\sum_{k\in\mathbb Z}
 |\widehat\psi(2^j(\xi+k))|^2,\qquad
W_d=\{\psi\in W:d_\psi=d\ \text{a.e. on }\mathbb R\}.
$$

Nonnegative sums take values in $[0,\infty]$. This permits divergence before finiteness is established. Representatives of an occurring $d$ may take arbitrary values on null sets. Countably many nonsingular affine substitutions preserve almost-everywhere agreement of representatives, as in `dimSum_congr`. No common bound on the ranks, regularity assumption, wavelet set, scaling function, or auxiliary path is given as input.

For any $\psi_0,\psi_1$ in the indicated set the conclusion gives a continuous $\gamma:[0,1]\to H$ with $\gamma(0)=\psi_0$, $\gamma(1)=\psi_1$ and $\gamma(s)$ in the set for every $s$. In the second theorem the quantifiers are $\forall s,\ d_{\gamma(s)}=d$ almost everywhere. A single exceptional set independent of all real times is unnecessary. The lemmas `path_between` and `path_between_equal_dimensions` of [Supplement.lean](../Supplement.lean) exhibit these quantifiers in Lean. In the fixed case, equality of the endpoint dimensions suffices since the first endpoint witnesses occurrence.

## The Fourier-side core

### Covariance, bases and the scale cut

[Atoms](../Wavelets/Atoms.lean), [Covariance](../Wavelets/Covariance.lean) and [Operators](../Wavelets/Operators.lean) prove `mem_W_iff`. For $f=\widehat\psi$ write

$$
M_k f(\eta)=e^{-2\pi i k\eta}f(\eta),\qquad
D_j f(\eta)=2^{-j/2}f(2^{-j}\eta).
$$

Here $D_j$ acts **in frequency**. It is the conjugate of the time-domain $D^j$. The Schwartz calculation and density extend the identities to every $L^2$ vector. `BasisFor f` says that $(D_jM_k f)_{j,k\in\mathbb Z}$ is a Hilbert basis. In particular, $\|f\|=1$.

Write $V_n$ for the closed span of the indices with $j<n$. In [Core](../Wavelets/Core.lean), `below f n` is $V_n$ and `core f` is $V_0$. These subspaces increase, and $D_nV_0=V_n$. By orthonormality and totality, $V_n$ is the orthogonal complement of the indices $j\ge n$. For $n\ge0$, modulation by $l\in\mathbb Z$ preserves that complement because $M_l D_j = D_j M_{2^j l}$ on the higher scales. This proves shift invariance for the required spaces, including $V_0$ and $V_1$. It also shows that the projection onto $V_0$ commutes with each $M_l$. No integer-valued shift $2^j l$ is assumed when $j<0$.

These facts implement the core properties in lines 438–447. Refinability is $V_0\subseteq V_1$. Each individual basis vector eventually belongs to $V_n$ and is eventually orthogonal to $V_{-n}$ as $n\to\infty$. The two limiting claims thus follow from totality. For the deformed spaces the proof establishes both limiting conditions directly.

### Range functions and projection identities

Let $C=[-1/2,1/2)$ with Lebesgue measure of mass one. Write $B=\ell^2(\mathbb Z;\mathbb C)$ and $Uf(\xi)=(f(\xi+k))_{k\in\mathbb Z}$. [FiniteIsometry](../Wavelets/FiniteIsometry.lean) constructs the surjective linear isometry $U:H\to L^2(C;B)$ by tiling the real line. The paper's $\mathcal T$ is $U\mathcal F$. The lemma `Fiber.ae_cell_iff` transfers a statement on $\mathbb R$ to a statement on almost every $\xi\in C$ for **every** $k\in\mathbb Z$ at $\xi+k$.

For a field of closed subspaces $J(\xi)\subset B$, `sections J` consists of the $g$ with $Ug(\xi)\in J(\xi)$ almost everywhere. The predicate `Projects K J` means

$$
U(P_Kg)(\xi)=P_{J(\xi)}Ug(\xi)\quad\text{a.e. for each }g.
$$

[Range](../Wavelets/Range.lean) derives membership, orthogonal complement membership and equality with the section space. `Projectable` requires the fiber projections to take strongly measurable sections to strongly measurable sections. Contractivity gives square integrability and `Projectable.projects`. For the spaces used in the proof, measurability is constructed from generators, including the endpoint limit.

[Duality](../Wavelets/Duality.lean) uses uniqueness of $L^1$ Fourier coefficients on the unit circle. It proves that orthogonality to every $M_k g$ is equivalent to pointwise orthogonality to $Ug$ almost everywhere. Likewise $(M_k g)_k$ is orthonormal precisely when $\|Ug(\xi)\|=1$ almost everywhere. Products of square-integrable sections are integrable by Cauchy–Schwarz. This is the step that permits countable generating families in [Generators](../Wavelets/Generators.lean).

In `BasisFor.core_range` enumerate the negative-scale atoms and take the closed span of their fiber values. This yields a field $J$ with `Projects (core f) J`. For $u=Uf$, one has $\|u\|=1$ and $u\perp J$ almost everywhere. The field for $V_1$ is $F=J\oplus\mathbb C u$ by `BasisFor.extension`. The exceptional sets for the countable generator and coordinate families can be combined.

The general correspondence in the paper (lines 267–325, Helson, de Boor–DeVore–Ron and Bownik) also states uniqueness modulo null sets and $J(\xi+l)=U_lJ(\xi)$ with $(U_lv)_k=v_{k+l}$, hence covariance by conjugation for the projections. The proof uses the countably generated case above and works directly on one cell, lifting the scalar dimension to the line by integer reindexing. It needs no classification theorem as an assumption.

## Why this dimension is the rank

The step from finite rank to the specific series in Theorem 2 is essential. For a wavelet, set

$$
S_f(x)=\sum_{j\ge1}|f(2^jx)|^2,\qquad
a_k(\xi)=\|P_{J(\xi)}e_k\|^2.
$$

[Core](../Wavelets/Core.lean) identifies the squared projection norm of a test function $g$ with the sum of its squared negative-scale coefficients. This sum is invariant under every $M_l$.

1. Choose a measurable $B_0\subseteq C$, a coordinate $k\in\mathbb Z$ and $S=B_0+k$. Initially restrict $S$ to a single dyadic annulus, so that its dilates $2^j S$ are disjoint. Use the test vector $Ug=\mathbf1_{B_0} e_k$. The modulus of $g$ is $\mathbf1_S$, while $\|Ug(\xi)\|=\mathbf1_{B_0}(\xi)$, and `Projects.diag_test` gives $\|P_{V_0}g\|^2=\int_{B_0}a_k$.
2. On the translated interval of length $1$, take Fourier coefficients of the product used in [Averaging](../Wavelets/Averaging.lean). At scale $-j$ with $j\ge1$, the shifts pick a residue class modulo $2^j$. Modulating $g$ cycles those classes. By Parseval the total over all residues is $\int_{2^j S}|f|^2$.
3. [DyadicAverage](../Wavelets/DyadicAverage.lean) proves `invariant_sum`. Averaging over $2^N$ consecutive shifts produces the factor $2^{-j}$ for $N\ge j$. The sum of the dominating masses is at most $\|f\|^2$ by disjointness. This justifies taking the limit through all scales. The constant projection energy therefore equals $\sum_{j\ge1}2^{-j}\int_{2^j S}|f|^2=\int_S S_f$.
4. Testing on every such measurable subset and covering the punctured line by countably many dyadic Shannon annuli proves $a_k(\xi)=S_f(\xi+k)$ almost everywhere. See [Spectral](../Wavelets/Spectral.lean). The omitted point has measure zero.
5. The periodization of $S_f$ is exactly $d_\psi$. Its integral over $C$ is $\|f\|^2\sum_{j\ge1}2^{-j}=1$. Thus it is finite almost everywhere. [FiniteTrace](../Wavelets/FiniteTrace.lean) compares the coordinate sum of $a_k$ with the sum of $1$ over an orthonormal basis of $J(\xi)$. Finiteness forces finite dimension, and [Dimension](../Wavelets/Dimension.lean), `projection_dimension`, gives $\dim J(\xi)=d_\psi(\xi)$ almost everywhere.

This proves the classical wavelet dimension identity used in lines 452–463, including finiteness and integrality almost everywhere. `wavelet_integral` and `wavelet_consistency` in [Supplement](../Supplement.lean) also verify $\int_C d_\psi=1$ and

$$
d_\psi(\xi/2)+d_\psi((\xi+1)/2)=d_\psi(\xi)+1
$$

almost everywhere. The second follows by splitting the translates into even and odd indices and using $\|Uf(\xi)\|=1$ almost everywhere. The proof paths themselves already have a one-dimensional detail at every stage.

## How the reconstruction uses Section 2

The following distinctions identify which general background statements are replaced by direct arguments. The source labels refer to lines 338–494. Throughout the table $V$ is closed and shift invariant. Pointwise assertions about spectral functions and range projections hold almost everywhere.

| Source claim and hypotheses | Use in Lean |
|---|---|
| For a shift-invariant $V$, $\sigma_V$ is the projection diagonal at zero, takes values in $[0,1]$, and its integer periodization equals the fiber rank. The two integrals agree. | Contractive orthogonal projections, the coordinate trace and the integral calculation above give the required core case. |
| $\sigma_{DV}(\xi)=\sigma_V(\xi/2)$. Inclusion gives monotonicity. Indicator $\sigma_V=\mathbf1_E$ characterizes the Fourier subspace supported on measurable $E$. | The proof uses the dilation of actual sections, directly matches the first coordinate in the new spaces, and proves tiling of the terminal support from the basis. It omits this general characterization. |
| Strong convergence of the projections of shift-invariant spaces implies local $L^1$ convergence of their spectral functions on every finite-measure set and a subsequence converging a.e. | [Limit](../Wavelets/Limit.lean) uses dominated convergence of projected squared norms on the cell. The projection limits on each finite-dimensional fiber are already known. |
| Integrable $\sigma_V$ implies $\bigcap_{j\ge1}D^{-j}V=\{0\}$. | [Intersection](../Wavelets/Intersection.lean) proves the needed version for almost everywhere finite-dimensional fibers and all $j\ge0$. For a refinable $V$, adding $j=0$ does not change the intersection. |
| Interleaving even and odd coordinates with the unitary $\mathcal E$ gives $P_{DV}(\xi)=\mathcal E(P_V(\xi/2)\oplus P_V((\xi+1)/2))\mathcal E^*$, and the two ranks add. | Dilation is transported by the multiplier and the projection limit. The supplementary scalar consistency law verifies the rank relation for the wavelets. |
| If $d$ is measurable, $1$-periodic, nonnegative integer-valued, has integral one and satisfies consistency, and $V$ is refinable and shift invariant with rank $d$, the core limits are equivalent to $\sigma_V(2^{-j}\xi)\to1$ a.e. A measurable unit section of the detail then reconstructs a wavelet of core $V$ and dimension $d$. | The development proves the two limits and the one-dimensional splitting for the constructed spaces. It uses the reconstruction implication directly, without the general spectral equivalence. |

For the intersection argument take a test $w$ with unit fiber norm. Each $U D_n w$ has norm one almost everywhere, while every fixed coordinate tends to zero by the bound $2^{-n/2}$. The vectors tend weakly to zero on such a fiber. For $D_n g$ lying in the prescribed section space, its fiber spans a subspace of dimension at most one inside a fixed finite-dimensional space at that frequency. The projections of $U D_n w$ onto those subspaces tend to zero in norm and are bounded by one. Dominated convergence yields $\langle w,g\rangle=0$. Modulations of the constant coordinate sections give totality, hence $g=0$. No rank bound enters the dominating function.

The other limit excludes nonzero $g$ with $D_{-n}g\in K^\perp$ for every $n\ge0$. See [the density argument](fibers.md) and [FiniteDensity](../Wavelets/FiniteDensity.lean). It uses the old core, approximation by compact support, and a vector in each moved fiber with the same zeroth coordinate and no greater norm.

## The multiplier and the path in Section 4

[Initial](../Wavelets/Initial.lean) obtains a measurable field from the initial wavelet. The span of the enumerated generators is closed at every good frequency because its closure is finite dimensional. On a null set harmless replacements produce everywhere-defined finite-dimensional data. These replacements are transported only through almost-everywhere identities.

For $\eta\in\mathbb R$ set $h(\eta)=|\sin(\pi\eta)/(\pi\eta)|$, $h(0)=1$, and $q(\eta)=|\cos(\pi\eta)|$. Both lie in $[0,1]$, $q$ is $1$-periodic and $h(2\eta)=q(\eta)h(\eta)$. At finite $t\ge0$ use multipliers $L_t=h^t$ and $Q_t=q^t$ with zeroth powers equal to one. The paper uses injectivity, self-adjointness and dense range to commute the closures of multiplier images with dilation. The proof in [Multiplier](../Wavelets/Multiplier.lean) uses the same identity on orthogonal complements. Indeed $L_tD_1=D_1 L_t Q_t$ and $Q_t$ is a nonzero scalar on almost every fiber. For any of these subspaces $J$, orthogonality to $A_t J$ is equivalent to $A_t v\perp J$ for the corresponding vector $v$, where $A_t$ is the positive diagonal multiplier. The scalar can therefore be cancelled. There is no assumption of closed multiplier range or a bounded inverse.

Write $J_t,F_t$ for the moved subspaces from [the fiber argument](fibers.md). At infinity take the two coordinate limits. `Realizes.move_step` proves

$$
 D_1g\in\mathrm{sections}(F_t)^\perp\quad\Longleftrightarrow\quad
 g\in\mathrm{sections}(J_t)^\perp .
$$

At finite time this is `Realizes.finite_step`. At infinity use `dilation_limit` along integer times. [Moving](../Wavelets/Moving.lean) proves $F_t=J_t\oplus\mathbb C u_t$ with $\|u_t(\xi)\|=1$ and $\dim J_t(\xi)=\dim J(\xi)$ at all times. The detail direction includes its phase. Write $K=\mathrm{sections}(J_t)$ and $g=U^{-1}u_t$. Then `Realizes.splitting` gives orthonormality of $(M_k g)_k$, membership in $K^\perp$, and

$$
D_{-1}v\in K^\perp
\quad\Longleftrightarrow\quad
v\in K^\perp\ \text{and}\quad
\langle M_k g,v\rangle=0\text{ for every }k.
$$

[Reconstruction](../Wavelets/Reconstruction.lean) telescopes this splitting using the two limits. Negative details lie in $K$, different scales are orthogonal, and an element perpendicular to all details has to vanish. The resulting basis has core exactly $K$. Rank comparison with the original field and integer periodicity then give equality of dimensions on $\mathbb R$ almost everywhere.

Finally $t=s/(1-s)$ for $0\le s<1$, with $s=1$ mapped to infinity. The inverse Fourier transform of $g$ follows a norm-continuous path starting at $\psi$ and ending with indicator modulus and both tilings. [Deformation](../Wavelets/Deformation.lean) proves `deformation`. The supplementary `Realizes.signal_constant` verifies that an MSF input retains its original phase and is fixed at every time. The separate regularity remark for Schwartz inputs at finite times (lines 938 onward) is outside the connectivity statements.

## Finishing both proofs

[The MSF argument](bridges.md) gives paths between any two MSF wavelets and also paths preserving a common dimension. The explicit Shannon set $[-1,-1/2)\cup[1/2,1)$ supplies an initial wavelet for Theorem 1. Join it to the MSF endpoint for an arbitrary wavelet and reverse the latter's deformation.

For Theorem 2 choose a wavelet in the occurring class. Given any other member, deform both to MSF endpoints. Every intermediate dimension equals $d$ almost everywhere by transitivity. Join the endpoints within the same MSF class and run the second deformation backwards. The resulting three pieces stay in $W_d$. The hypothesis of occurrence is used to supply a base point, exactly as required by `IsPathConnected`.

## Background cited in the manuscript

The numbered statements above refer to the supplied manuscript. These are selected references from its bibliography for the mathematical background of Sections 2–4.

- H. Helson, [*Lectures on Invariant Subspaces*](https://doi.org/10.1016/C2013-0-12454-3), Academic Press, 1964, Lecture VI.
- C. de Boor, R. A. DeVore and A. Ron, [The structure of finitely generated shift-invariant spaces in $L^2(\mathbb R^d)$](https://doi.org/10.1006/jfan.1994.1003), J. Funct. Anal. 119 (1994), 37–78.
- L. Baggett, H. Medina and K. Merrill, Generalized multi-resolution analyses and a construction procedure for all wavelet sets in $\mathbb R^n$, J. Fourier Anal. Appl. 5 (1999), 563–573.
- M. Bownik, [The structure of shift-invariant subspaces of $L^2(\mathbb R^n)$](https://doi.org/10.1006/jfan.2000.3635), J. Funct. Anal. 177 (2000), 282–309.
- M. Unser and T. Blu, [Fractional splines and wavelets](https://doi.org/10.1137/S0036144598349435), SIAM Rev. 42 (2000), 43–67.
- Z. Rzeszotnik, Calderón's condition and wavelets, Collect. Math. 52 (2001), 181–191.
- M. Bownik and Z. Rzeszotnik, [The spectral function of shift-invariant spaces](https://doi.org/10.1307/mmj/1060013204), Michigan Math. J. 51 (2003), 387–414.
- M. Bownik and Z. Rzeszotnik, [Open problems in wavelet theory](https://arxiv.org/abs/1905.08230), Oper. Theory Adv. Appl. 278 (2020), 77–100, Conjecture 2.1.
