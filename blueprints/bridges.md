# Paths between minimally supported frequency wavelets

This guide follows *Wavelets Connectivity Problem* by Marcin Bownik, Gustavo Adolfo Garrigós Aniorte, Eugenio Hernández Rodríguez, Vjekoslav Kovač, Morten Nielsen, Ziemowit Rzeszotnik, Hrvoje Šikić, Fernando Soria de Diego and Darrin Speegle, dated 26 December 2026. Line numbers refer to the supplied `wavelet_connectivity_new.tex`.

The main source is §5, lines 999–1164, including both parts of the proposition labelled `prop:msf-bridge`. The endpoint and phase arguments come from §4, lines 919–936 and 980–995. The relevant definitions and goals are in §1, lines 127–137, 147–162 and 195–211. This guide starts with the endpoint of the deformation. See [the fiber construction](fibers.md) for the preceding deformation. The separate Schwartz regularity remark falls outside the scope of the bridges.

## What must be joined

Write $I=[0,1]$ and $H=L^2(\mathbb R;\mathbb C)$, with Lebesgue measure and the norm topology. Write $|A|$ for the measure of $A$ and $A\triangle B$ for symmetric difference. A family of measurable sets $p:I\to\mathcal P(\mathbb R)$ is continuous in symmetric difference when

$$
\forall s\in I,\qquad \lim_{t\to s}|p(t)\triangle p(s)|=0.
$$

For sets of finite measure, the measure of symmetric difference is a metric modulo null sets. Lean works directly with measurable representatives. `Wavelets.SetPath` requires each set to be a wavelet set and the displayed limit at every time. Endpoints of the fixed-dimension set path are actual set equalities. Statements about tilings and dimensions hold almost everywhere. Each time has its own almost-everywhere statement.

The paper asks for two kinds of paths.

1. For arbitrary wavelet sets $E,F$, find a continuous path of wavelet sets with endpoints $E,F$.
2. If $d_E=d_F$ almost everywhere, choose the path with $d_{p(t)}=d_E$ almost everywhere for **every** $t\in I$.

Each path must also lift to a norm-continuous path with any prescribed wavelet phases at the two ends. The table lists the main declarations. Shorter names below are in the namespace of the linked module.

| Declaration | Assumptions | Conclusion |
|---|---|---|
| `Wavelets.Exchange.fixed_bridge` | $E,F$ are wavelet sets with equal dimension a.e. | The full set path in item 2 |
| `Wavelets.Exchange.reduce_bridge` | $E,F$ are wavelet sets | A set path from $E$ to a wavelet set $G$ with $d_G=d_F$ a.e. |
| `Wavelets.lift_tiles` | A continuous wavelet-set path and two vectors in $H$ with the required Fourier moduli | A path between those vectors, with the specified moduli, dimensions and norm estimate |
| `Wavelets.msf_fixed_join` | Two MSF vectors with dimension $d$ a.e. | A join in `MSFd d` |
| `Wavelets.msf_join` | Two MSF vectors | A join in `MSF` |

For item 1, take $p$ from `reduce_bridge` and $q$ from `fixed_bridge` for $G,F$. The set path uses $p(2t)$ for $0\le t\le1/2$ and $q(2t-1)$ for $1/2\le t\le1$. Both give $G$ at the join. The proof of `msf_join` lifts these two legs separately and concatenates the paths in $H$. There is no separate wrapper for the concatenated unrestricted set path.

## Wavelet sets and dimensions

### Two tilings and the corresponding wavelets

In [ExchangeDefs.lean](../Wavelets/ExchangeDefs.lean), `Exchange.ind` is the indicator with values in $[0,\infty]$. For $h:\mathbb R\to[0,\infty]$ define

$$
P h(x)=\sum_{k\in\mathbb Z}h(x+k),
\qquad Q h(x)=\sum_{j\in\mathbb Z}h(2^j x).
$$

These are `per` and `dyadic`. A wavelet set $E$ is a measurable subset of $\mathbb R$ with $P\mathbf 1_E=Q\mathbf 1_E=1$ a.e. In Lean this is `Exchange.IsWaveletSet E`. `one_iff_unique` in [ExchangeCore.lean](../Wavelets/ExchangeCore.lean) translates a unit sum of indicators into exactly one hit. For any measurable $A$,

$$
\int_{[0,1)}P\mathbf 1_A(x)\,dx=|A|.
$$

`integral_per` in [ExchangePath.lean](../Wavelets/ExchangePath.lean) splits the real line into the intervals $[k,k+1)$. In particular $|E|=1$. The argument uses the period $[0,1)$, equivalent by periodicity to the centered period used for fibers.

[PhaseDefs.lean](../Wavelets/PhaseDefs.lean) defines `HasModulus f E` as $|f|=\mathbf 1_E$ a.e. The transform uses $e^{-2\pi i x\xi}$. [Bridge.lean](../Wavelets/Bridge.lean) defines `MSF` by existence of a wavelet set $E$ with this modulus for $f=\widehat\psi$. The paper starts with a wavelet having indicator Fourier modulus. Here is how the two descriptions enter the proof, following lines 1004–1008.

#### From tilings to a wavelet

Write $f=\omega\mathbf 1_E$ with a measurable phase of modulus one on $E$. In [MSF.lean](../Wavelets/MSF.lean), `IsTranslationTile` requires only measurability and the integer tiling. `MSF.fundamental` and `MSF.projection` identify the restriction of Lebesgue measure to $E$ with normalized Haar measure under reduction modulo one. `MSF.section_exists` recovers the representative by periodizing the identity restricted to $E$. The inverse is valid a.e.

Removing the phase gives a function on $\mathbb R/\mathbb Z$. `one_scale_of_translates` transports Mathlib's `orthonormal_fourier` and `fourierBasis` from `Mathlib.Analysis.Fourier.AddCircle`. The functions $e^{-2\pi i k\xi} f(\xi)$, $k\in\mathbb Z$, are orthonormal. Every $g\in H$ orthogonal to them vanishes a.e. on $E$.

#### All scales

The time atoms are $2^{j/2}\psi(2^j x-k)$ for $j,k\in\mathbb Z$. The transformed atoms are $2^{-j/2} e^{-2\pi i k2^{-j}\xi} f(2^{-j}\xi)$, supported on $2^j E$. Unitary dilation transports the one-scale result. Distinct scales are orthogonal by disjointness. A vector orthogonal to every scale vanishes by covering. [FromTiles.lean](../Wavelets/FromTiles.lean) proves `atom_supported`, `atom_orthonormal`, `atom_total` and `wavelet_of_tile`. The last uses Mathlib's `HilbertBasis.mkOfOrthogonalEqBot`. Thus `msf_subset` gives $\mathrm{MSF}\subseteq\mathcal W$ with no phase restriction beyond the modulus.

#### From a wavelet to tilings

The paper derives integer tiling for a general indicator-modulus wavelet by uniqueness of the Fourier coefficients of $P\mathbf 1_E$. The bridges need this direction only for the endpoint of §4. There, for a.e. $\xi\in[-1/2,1/2)$ exactly one coordinate $p(\xi)\in\mathbb Z$ carries the unit phase. The paper uses

$$
E=\bigcup_{k\in\mathbb Z}(\{\xi\in[-1/2,1/2):p(\xi)=k\}+k).
$$

The limiting detail fibers are $\mathbb C e_{p(\xi)}$. Their frequency space is $L^2(E)$, and reconstruction yields $L^2(\mathbb R)=\bigoplus_{j\in\mathbb Z}L^2(2^j E)$.

In [FiniteMSF.lean](../Wavelets/FiniteMSF.lean), `Fiber.Field.endSet` takes the frequencies where the modulus is one. `endSet_translation` and `endSet_modulus` follow from the same coordinate formula. Given that integer tiling, indicator modulus and a complete orthonormal frequency system, `tile_of_translation_basis` proves dyadic tiling. `dyadic_avoids` uses one-scale completeness to rule out overlap, and `dyadic_covers` tests the uncovered set inside $[-n,n]$ for every $n\in\mathbb N$. This proves the endpoint implication `Fiber.Field.signal_msf` once the signal at time $1$ is a wavelet. The supplementary theorem [`waveletSet_of_modulus`](../Supplement.lean) handles an arbitrary indicator-modulus wavelet. Its translate sum is one by the unit-norm fiber identity. The same dyadic argument applies. Thus `msf_iff` proves equivalence with the definition in the introduction.

### The generalized scaling set

For a measurable set $E$, let

$$
S_E=\bigcup_{j\ge1}2^{-j}E,\qquad
d_E(\xi)=\sum_{j\ge1}\sum_{k\in\mathbb Z}\mathbf 1_E(2^j(\xi+k)).
$$

The names are `Exchange.core` and `Exchange.dimension`. The implementation uses $j=n+1$ for $n\in\mathbb N$ and nonnegative extended sums. This set-valued `core` differs in type from the Hilbert subspace `Wavelets.core`. The paper, lines 1019–1023, identifies the Fourier image of the negative-scale subspace with $L^2(S_E)$ by the one-scale bases and the disjoint negative dilates. The bridges obtain the needed identity directly from indicators. For a wavelet set $E$ and $|\widehat\psi|=\mathbf 1_E$ a.e.,

$$
\dim_\psi=d_E=P\mathbf 1_{S_E}\quad\text{a.e.}
$$

`dimension_of_modulus` handles countably many nonsingular affine substitutions. `IsWaveletSet.ind_core` counts the negative dilates using dyadic uniqueness. `IsWaveletSet.core_dimension` interchanges the nonnegative sums. The phase disappears from the dimension formula.

The identities used below, from lines 1032–1037, are proved in [ExchangeCore.lean](../Wavelets/ExchangeCore.lean). Write $S=S_E$.

- `core_down` gives $S/2\subseteq S$ and its iterates. `double_core` gives $2S=S\cup E$. `outside_core` and `recover` give $E=2S\setminus S$ up to null sets.
- `volume_shrink` and `volume_scale` multiply measure by $2^{-j}$ and $2^j$ for $j\in\mathbb N$. `volume_core` sums the geometric series to obtain $|S|=\sum_{j\ge1}2^{-j}|E|=1$. Thus `per_finite` applies and $P\mathbf 1_S$ is finite a.e. No uniform bound on the number of representatives in a class is assumed.
- `exhaust` gives $\bigcup_{n\ge0}2^nS=\mathbb R$ a.e. Almost every halving orbit eventually belongs to $S$ and then stays there. The paper applies the same observation to $C_0=S_{E_0}\cap S_F$. Lean uses exhaustion by $S_{E_0}$ inside $S_F$, which gives the same error there since $S_F$ is closed under halving.

For the terminology, §5 cites Bownik, Rzeszotnik and Speegle (2001), Definition 3.1 and Proposition 3.2, and Arambašić, Bakić and Rajić (2010), p. 3. Integer-translation congruence in the paper means a countable measurable partition whose integer translates partition the other set. In [Exchange.lean](../Wavelets/Exchange.lean), `Matched T A` requires a bijection $\tau:T\to A$ with $\tau(x)-x\in\mathbb Z$. `Matched.per_eq` proves equality of the counts in every class by reindexing. For measurable $T,A$, `Matched.volume_eq` follows by integration. Measurability of $\tau$ is needed later for the moving pieces, and is supplied there.

## Fixed dimension, §5 Steps 1–3

Fix wavelet sets $E_0,F$ with $d_{E_0}=d_F$ a.e. Let $B=S_F$ and $S_0=S_{E_0}$. At any stage write $E$ for the current wavelet set and $S=S_E$. The invariant is $d_E=d_F$ a.e. The aim of each exchange is to enlarge $S\cap B$.

### Step 1a. Find a piece to exchange

Lines 1040–1053 define $R=B\cap E=(B\setminus S)\cap2S$ modulo null sets. If $|S\triangle B|>0$, then $|B\setminus S|>0$ because both sets have measure one. Halve a point of $B\setminus S$ until it first enters $S$. The preceding point lies in $R$ for a.e. starting point. Hence $B\setminus S\subseteq\bigcup_{j\ge0}2^j R$ a.e., so $|R|>0$. Lean uses this halving argument quantitatively in Step 2 and can run a step even when $R$ is null.

For almost every $b\in R$, the finite counts of $S$ and $B$ in $b+\mathbb Z$ agree. Since $b\in B\setminus S$, some $b+k$ lies in $S\setminus B$. Otherwise the count for $B$ would be at least one larger. This is `exists_match` in [ExchangeLayer.lean](../Wavelets/ExchangeLayer.lean).

The paper chooses one integer $k(b)$ measurably, for example by the order $0,1,-1,2,-2,\ldots$, and partitions $R$ by the level $L\ge1$ at which $\tau(b)=b+k(b)\in2^{-L}E$. Its first $L-1$ doublings stay in $S$. The implementation reverses the order of selection. For each $L=j+1$ it defines `layer E F j` by

$$
R_L=\{b\in E\cap B:P\mathbf 1_E(b)=1,\ \exists k\in\mathbb Z,\ b+k\in 2^{-L}E\setminus B\}.
$$

`measurable_layer` uses a countable union and `layer_cover` proves these layers cover $R$ a.e. They can overlap. Within one layer, `select_match` and `layer_matching` choose the first eligible integer in a fixed surjective enumeration of $\mathbb Z$ by $\mathbb N$, using Mathlib's `measurable_find`. If two images coincide, their preimages are in the same integer class in $E$. The unit count forces them to agree. The image of each measurable subpiece is measurable by `MeasurableSet.image_of_measurable_injOn` and has the same measure by `Matched.volume_eq`.

Thus `layer_bound` gives $|R_L|\le 2^{-L}$. Summing these bounds gives the paper's tail estimate

$$
\sum_{L>N}|R_L|\le2^{-N}\qquad(N=0,1,2,\ldots).
$$

The formal convergence proof uses the summable bound directly. Overlap changes the partition equality for $|R|$ to the sufficient inequality $|R|\le\sum_{L\ge1}|R_L|$.

### Step 1b. Exchange two pairs of representatives

Fix $L\ge1$, measurable $T\subseteq R_L$, and $A=\tau(T)$. Then $T\subseteq B\cap E$, $A\subseteq 2^{-L}E\setminus B$, and $2^LA\subseteq E\setminus B$ by downward closure of $B$. In particular $T$ and $2^LA$ are disjoint. Lines 1055–1082 and the figure give

$$
E[T]=\bigl(E\setminus(T\cup 2^LA)\bigr)\cup(A\cup 2^LT).
$$

The prescription is `Exchange.exchange`. The paper credits Rzeszotnik and Speegle (2002), Proposition 3.1 for a constant shift and equations (2.8) and (2.13) for the two pairings. Here shifts may depend on $b$.

- **Translation.** Replace $b$ by $\tau(b)$ and $2^L\tau(b)$ by $2^Lb$. The shifts are $k(b)$ and $-2^L k(b)$, both integers. `Matched.scale_both` proves the scaled matching at every nonnegative level.
- **Dilation.** Replace $b$ by $2^Lb$ and $2^L\tau(b)$ by $\tau(b)$. `dyadic_scale` reindexes the whole integer orbit sum. In the paper the added pieces lie in $2^{-L}E$ and $2^LE$, disjoint a.e. from each other and $E$. Lean first adds the three surviving or new indicators with multiplicity. Their periodization is one, forcing the multiplicity to be at most one a.e. This gives the indicator of their union, so both tilings pass to $E[T]$.
- **Dimension.** A doubling adds one periodization, $d_{2A}=P\mathbf 1_A+d_A$. Induction with the scaled matchings gives $d_A+d_{2^LT}=d_T+d_{2^LA}$ pointwise. `dimension_double` and `Matched.dimension_balance` use only addition, valid even at an infinite count. `exchange_preserves` concludes that $E[T]$ is a wavelet set and $d_{E[T]}=d_E$ a.e. Its hypotheses allow $L=0$ too. It suffices that $T,A$ are measurable and matched, and that $T,2^LA$ are disjoint subsets of $E$.

The paper's scaling-set computation at lines 1084–1092 is

$$
S_{E[T]}=
\left(S\setminus\bigcup_{j=0}^{L-1}2^jA\right)
\cup\bigcup_{j=0}^{L-1}2^jT.
$$

Moving one representative down and the other up changes exactly these levels on different dyadic orbits. The paired levels have shifts $2^jk(b)$. Removed points are outside $B$ and added points are outside $S$ a.e. Some added points can also be outside $B$. Lean uses the dimension balance above and proves the precise inclusion needed for progress separately in `exchange_gain`

$$
(S\cap B)\cup T\ \subseteq\ S_{E[T]}\cap B .
$$

Indeed, a positive doubling of an old point in $S\cap B$ that met $T$ can be continued up to $2^LT$. If it met $2^LA$ after $j$ doublings with $j\le L$, downward closure would put a point of $A$ in $B$. When $j>L$, the earlier hit at $A$ already suffices. Every point of $T$ reaches $2^LT$ after the positive number $L$ of doublings.

### Step 1c. Move continuously within the layer

At lines 1094–1098 the paper uses nested subsets $T_t$ of mass $t|R_L|$. The distribution $x\mapsto |R_L\cap(-\infty,x]|$ is continuous, with limiting values $0,|R_L|$. For this parametrization the four changed pieces are disjoint a.e., giving

$$
|E[T_t]\triangle E[T_s]|=2(1+2^L)|t-s|\,|R_L|.
$$

[ExchangePath.lean](../Wavelets/ExchangePath.lean) uses a different speed. Its `threshold` and `cut` are

$$
h(x)=\frac{\arctan x+\pi/2}{\pi}\in(0,1),\qquad
T_t=\{x\in R_L:h(x)\le t\}.
$$

The cuts are nested, measurable, empty at $0$ and full at $1$. No linear dependence of mass on time is claimed for this choice. For each $t$, at most one original point has $h(x)=t$. Each of $x\mapsto x$, $x\mapsto\tau(x)$, $x\mapsto2^Lx$ and $x\mapsto2^L\tau(x)$ is injective on the layer. Membership in each image of the cut is locally constant in time away from the image of that exceptional point. `ae_cut_image` proves this statement.

Every intermediate set lies in $E\cup E[R_L]$ of measure at most two. `continuous_in_measure` uses dominated convergence of indicators. `exchange_path` gives continuity, exact endpoints, the two tilings and the fixed dimension at all times. The paper notes that agreement with the target increases along the path. The formal proof needs only the inclusion relative to the start of the step at every time.

### Step 2. Repeat until the error tends to zero

At each stage $n\ge0$ let $E_n$ be the current tile, $S_n=S_{E_n}$, $C_n=S_n\cap B$, $R_n=E_n\cap B$ and $R_{n,L}$ its available layers. Use a largest layer, of mass $g_n$. Since the bounds $2^{-L}$ tend to zero, if one layer has positive measure only finitely many can equal or exceed it. In the all-zero case any layer suffices. `layer_max` and `exchange_step` produce a path ending at $E_{n+1}$ with

$$
C_n\subseteq C_{n+1},\qquad
|C_n|+|R_{n,L}|\le |C_{n+1}|\le 1
\quad(L\ge1).
$$

The gain follows because $R_{n,L}$ for the chosen layer is disjoint a.e. from $C_n$. In particular $|C_{n+1}\setminus C_n|\ge g_n$ and $\sum_{n\ge0}g_n\le1$. The paper, lines 1101–1106, uses $g_n\to0$ and $|R_n|\le Ng_n+2^{-N}$ for every integer $N\ge1$.

[ExchangeConvergence.lean](../Wavelets/ExchangeConvergence.lean) applies the same telescoping bound `gain_limit` to **each fixed** $L$. Then `boundary_limit` uses Mathlib's `tendsto_lintegral_filter_of_dominated_convergence` for counting measure with majorant $2^{-L}$ of total mass one. It follows that $|R_n|\to0$.

For lines 1108–1111, define the local error $a_{n,M}=|(B\setminus S_n)\cap 2^M S_0|$ for $M\ge0$. Agreement on $C_0$ gives $a_{n,0}=0$. `error_subset` considers the half of an erroneous point. If that half belongs to $S_n$ the point is in $R_n$. Otherwise the half is an erroneous point in the previous region. Thus

$$
a_{n,M+1}\le |R_n|+2 a_{n,M}.
$$

Iteration gives the manuscript's bound for $M\ge1$,

$$
|B\setminus S_n|\le |B\setminus 2^M C_0|+(2^M-1)|R_n|.
$$

Indeed $B\cap 2^M S_0=B\cap 2^M C_0$ by downward closure. Lean uses `local_error_limit` to prove $a_{n,M}\to0$ for fixed $M$, then `exhaust_limit` and `global_error_limit` split a positive tolerance into two halves. First choose $M$ so the outside error is small, then increase $n$. Equal unit masses imply $|S_n\triangle B|=2|B\setminus S_n|\to0$.

### Step 3. Include the last endpoint

On the entire $n$th exchange, the intermediate scaling set $S(t)$ retains $C_n$. Since both scaling sets have measure one, $|S(t)\triangle B|\le |S_n\triangle B|$. Recovery of a tile as $2S\setminus S$ bounds its error by the errors of $2S$ and $S$. The constant in lines 1114–1117 therefore appears in `wavelet_error_bound` in the equivalent form

$$
|E(t)\triangle F|\le3|S(t)\triangle B|
=6|B\setminus S(t)|\le 6|B\setminus S_n|.
$$

[ExchangeBridge.lean](../Wavelets/ExchangeBridge.lean) takes the supremum over all times of each step. [Glue.lean](../Wavelets/Glue.lean), `Wavelets.glue_sets`, traverses the steps on $[1-2^{-n},1-2^{-(n+1)}]$ by linear rescaling and sets the value at $1$ to $F$. Adjacent endpoints coincide. Locally before $1$ a finite closed cover suffices. At $1$ the uniform error just proved tends to zero. The paper continues constantly at $F$ after finite termination. Lean can keep taking zero-measure steps, which is constant modulo null sets once the scaling sets agree. `fixed_bridge` proves the full fixed-dimension conclusion, including the prescribed last representative.

## Unrestricted paths, §5 reduction to a common dimension

Let $E,F$ now be arbitrary wavelet sets. The goal of lines 1120–1159 is a continuous exchange from $E$ to some $G$ with $d_G=d_F$ a.e. There is no constant-dimension claim on this first leg. The fixed-dimension construction then applies to $G,F$.

### Why a first return gives the needed matching

The manuscript uses the interpolation map of Larson (2007), §5.1. Given a prospective wavelet set $G$, let $p_G(y)$ be the unique integer translate in $G$ of $y\in F$. For $k\in\mathbb Z$ set

$$
\Phi(2^k y)=2^k p_G(y).
$$

Modulo null sets this is a measurable bijection by the dyadic tilings and the bijection of translation representatives. It maps $S_F$ onto $S_G$. Outside $S_F$ one has $k\ge0$, so $\Phi(z)-z$ is an integer.

Suppose a.e. $z\in S_G$ returns to $S_G$ under a positive iterate. Let $r(z)\ge1$ be the first return time. Then $\Phi^{r(z)-1}z\in S_F$. All preceding steps begin outside $S_F$. The match is an integer translate, including a shift of zero for an immediate return. It is injective because the first backward hit of $S_G$ from the matched point, including that point, recovers the start. In the paper the measurable matching preserves measure piecewise and its image has measure $|S_G|=|S_F|=1$. This proves integer-translation congruence and hence equality of dimension. The Lean proof implements the finite part of this argument for the specific $G$ below, without defining $\Phi$ on exceptional orbits.

### Which orbits to switch

[ReductionData.lean](../Wavelets/ReductionData.lean) makes the a.e. qualifications explicit. Let $A$ be the conull measurable set on which both tilings hold for both $E$ and $F$. `Reduction.C E F` is

$$
C=\{x:\ \forall i\in\mathbb Z,\ \forall q\in\mathbb Q,\ 2^i x+q\in A\}.
$$

This countable intersection is conull by nonsingularity. It is stable under every integer translation and dyadic dilation, including inverse operations. It allows arbitrary finite iterations without further exclusions. The selectors in `data_exists` give measurable bijections

$$
a:E\cap C\longrightarrow F\cap C,\quad a(x)=2^{j(x)}x,
\qquad
T:E\cap C\longrightarrow E\cap C,\quad T(x)=a(x)+k(x),
$$

where $j(x),k(x)\in\mathbb Z$ are the unique applicable exponent and shift. Extend $T$ by the identity and $j$ by zero outside $E\cap C$.

For a measurable union $U$ of whole $T$-orbits in this tile, lines 1132–1137 use

$$
E_U=(E\setminus U)\cup a(U).
$$

The map $a$ preserves the dyadic class, and $a(U)$ is translation congruent to $T(U)=U$. [ReductionTiles.lean](../Wavelets/ReductionTiles.lean) proves `Data.translation` and `Data.dilation` for the family of invariant sets used below. On an orbit through $x\in E\cap C$ the representative exponent of $F$ is $j(x)$, and that of $E_U$ is $j(x)$ if $x\in U$ and $0$ otherwise. Call the latter exponent $b_U(x)$. The theorem `core_criterion` gives

$$
2^q x\in S_{E_U}\ \Longleftrightarrow\ q<b_U(x),\qquad
2^q x\in S_F\ \Longleftrightarrow\ q<j(x)
\quad(q\in\mathbb Z).
$$

The strict inequalities exclude the representatives themselves. In particular, switching gives agreement with $S_F$ on the whole dyadic orbit.

For $n\in\mathbb N$, put

$$
J_0(x)=0,\qquad J_n(x)=\sum_{i=0}^{n-1} j(T^i x),\qquad
D=\{x\in E:J_n(x)<0\text{ for every }n\ge1\}.
$$

Lines 1139–1149 choose $U=\bigcup_{n\in\mathbb Z}T^n D$ and $G=E_U$. On switched orbits, $a(x)\in F\cap G$ and $\Phi$ fixes the orbit. On the remaining ones, $p_G(a(x))=T(x)$ and $\Phi(x)=2^{-j(x)}T(x)$. Hence for $m\ge1$,

$$
\Phi^n(2^{-m}x)=2^{-m-J_n(x)}T^n x .
$$

Since an unswitched $x$ lies outside $D$, some positive $n$ has $J_n(x)\ge0$. At this iterate the exponent is strictly negative and the point is back in $S_G$. Lean implements the switching up to a null exceptional set, which suffices for the a.e. matching.

### Select one visit per orbit

[ReductionOrbit.lean](../Wavelets/ReductionOrbit.lean) works in the namespace `Wavelets.Exchange.Reduction.Motion`. It only needs a measurable injective $T$, a measurable integer exponent $j$, and $T(x)=2^{j(x)}x+q$ with some rational $q$ at each $x$. Integer one-step shifts from the construction satisfy this condition. Rational intercepts remain a countable family under iteration. `iter_affine` gives $T^n(x)=2^{J_n(x)}x+q$ on measurable pieces indexed by the exponent and intercept.

Lines 1151–1156 cite Ionascu, Larson and Pearcy (1998) for earlier use of measurable selections in paths of wavelet sets. The first positive return map $R$ to $D$, where defined, is injective by first return and injectivity of $T$. Every return has slope at most $1/2$, since the cumulative exponent is a strictly negative integer. In the paper the image of the $m$th return has measure at most $2^{-m}|D|$ and includes all points with at least $m$ earlier visits. Thus a.e. point has finitely many earlier visits. The first visits form $W=D\setminus\operatorname{ran}R$. The exceptional orbits remain null because both directions are piecewise nonsingular affine maps.

Lean expresses the first-visit set and orbit saturation as follows.

$$
W=D\setminus\bigcup_{n\ge1}T^n(D),\qquad
\operatorname{sat}(A)=\{x:\exists i,j\in\mathbb N,\ \exists w\in A,\ T^j w=T^i x\}.
$$

Using two nonnegative iterates makes no explicit inverse necessary. `measurable_W` and `measurable_sat` use countable unions, measurable preimages and injective measurable images. `invariant` proves $Tx\in\operatorname{sat}(A)$ exactly when $x\in\operatorname{sat}(A)$. `unique_visit` and `common_visit` show there is at most one $w\in W$ in a selected orbit.

The formal proof applies contraction directly to the exceptional part. Set $Z=D\setminus\operatorname{sat}(W)$, called `bad`. Every point of $Z$ has an earlier visit in $D$, necessarily in $Z$ by invariance. Choosing the nearest earlier visit shows

$$
Z\subseteq\bigcup_{n\ge0}T^{n+1}(P_n),
$$

where $P_n\subseteq Z$ consists of points whose first positive return to $Z$ occurs at time $n+1$. The $P_n$ are measurable and disjoint. Splitting each into its affine pieces gives $|T^{n+1}(P_n)|\le |P_n|/2$. Consequently $|Z|\le |Z|/2$, and $|Z|\le |D|\le |E|=1$ forces $|Z|=0$. These steps are `has_previous`, `bad_cover`, `piece_disjoint`, `cell_bound`, `piece_bound` and `null_bad`. Thus switching $\operatorname{sat}(W)$ suffices. The construction `good` applied to the complement of $Z$ also excludes all relevant dyadic pullbacks of the exceptional set.

### Continuity of the switch

In lines 1158–1159 the paper saturates $W\cap(-\infty,s]$ for $s\in\mathbb R$, starting with the empty set at $-\infty$ and finishing with the whole chosen saturation at $+\infty$. Lean uses the same $h$ as for the fixed-dimension paths. Define for $t\in I$

$$
U_t=\operatorname{sat}(\{w\in W:h(w)\le t\}),\qquad
G_t=(E\setminus U_t)\cup a(U_t).
$$

Then $U_0=\varnothing$, $U_1=\operatorname{sat}(W)$, $G_0=E$, and $G=G_1$. `Motion.U_invariant` and `Data.G_isWaveletSet` show every $G_t$ is a wavelet set. By `crossing` each selected orbit has a single switch time. At each fixed $t$ at most one $w$ has $h(w)=t$. Its saturation and the image of the saturation under $a$ are countable. Away from this null set membership in $G_s$ is eventually constant as $s\to t$. At the endpoints all thresholds are strictly interior. `ae_sat_image` and `Data.G_continuous` use dominated convergence inside $E\cup F$, whose measure is at most two.

### The return argument in Lean

[ReductionReturn.lean](../Wavelets/ReductionReturn.lean) encodes the pre-return stages by `Data.Trail`. Start at $(x,q)$ with $x\in E\cap C$, $q<b_{U_1}(x)$, representing $2^q x\in S_G$. Stop at $(y,r)$ when $r<j(y)$, meaning $2^r y\in S_F$. On an unswitched orbit with $r\ge j(y)$ take the step

$$
(y,r)\longmapsto(Ty,r-j(y)).
$$

The represented point changes by $2^{r-j(y)}k(y)\in\mathbb Z$. The exponent is nonnegative here, which is essential for integrality. `Trail.shift` sums these shifts. Switched starts are already terminal. For an unswitched start outside $Z$, one has $q<0$ and some $J_n(x)\ge0$ for $n\ge1$. If all earlier steps were possible, the resulting exponent $q-J_n(x)$ would be negative. Every step produces a nonnegative exponent. This contradiction proves termination in `reaches`.

`Trail.unique` recovers the starting pair from the final pair. Two positive-length trails can be shortened by injectivity of $T$. A zero-length start cannot equal a positive-step endpoint on an unswitched orbit because their exponents have opposite inequalities relative to zero. Uniqueness of dyadic representatives then gives `Match.unique` even for different lengths. `ae_match`, `Match.in_target` and `Match.translation` supply an integer-translate match in $S_F$ for a.e. point of $S_G$.

[Reduction.lean](../Wavelets/Reduction.lean) applies this statement simultaneously to the countably many translates $x+k$ for a.e. $x$. Choosing matches separately within a class gives an injection and proves the inequality `Data.per_le`

$$
P\mathbf 1_{S_G}(x)\le P\mathbf 1_{S_F}(x)\quad\text{a.e.}
$$

Both measurable sides have integral one on $[0,1)$. Mathlib's `ae_eq_of_ae_le_of_lintegral_le` yields equality a.e. there. Periodicity and the shifts $-\lfloor x\rfloor$ extend equality a.e. to $\mathbb R$. `Data.dimension_eq` gives $d_G=d_F$ a.e. This reasoning requires no global measurable choice of the matches. `reduce_bridge` combines the dimension conclusion with the continuous path just constructed.

## Prescribed phases and final joins

### The quantitative lift

Lines 980–995 and 1008 refer to the same phase construction. Let $p:I\to\mathcal P(\mathbb R)$ have measurable unit-measure values and be continuous in symmetric difference. Let $f,g\in H$ satisfy $|f|=\mathbf 1_{p(0)}$ and $|g|=\mathbf 1_{p(1)}$ a.e. These suffice for `phase_lift_estimate` in [Phase.lean](../Wavelets/Phase.lean), even without the tilings.

For wavelet sets the paper extends each phase measurably and periodically by the unique translation representative of its class. The formal proof allows any measurable unit extensions, since the one-scale theorem removes a general phase on a tile. It uses $u(z)=\exp(i\operatorname{Arg} z)$ for $z\in\mathbb C$, giving $u(0)=1$ and $u(z)=z$ when $|z|=1$. At each frequency $\eta\in\mathbb R$ put

$$
\omega_0=u(f(\eta)),\qquad \omega_1=u(g(\eta)),\qquad
\beta=\operatorname{Arg}(\omega_1/\omega_0),\qquad |\beta|\le\pi.
$$

Division by a unit is multiplication by its conjugate. For $t\in I$ the frequency-side path is represented by

$$
q_t(\eta)=\omega_0 e^{it\beta}\mathbf 1_{p(t)}(\eta).
$$

`Phase.arc_zero`, `Phase.arc_one` and `Phase.norm_arc` verify the endpoint phases and modulus. `Phase.sample_measurable` and `Phase.sample_memLp` prove measurability and square integrability for each time. The a.e. endpoint formulas become equalities in $H$. There is no need to choose representatives simultaneously on a common conull set for all real times.

On $p(t)\triangle p(s)$ the squared difference is one. On the intersection use $|e^{it\beta}-e^{is\beta}|\le\pi |t-s|$, from Mathlib's `Real.norm_exp_I_mul_ofReal_sub_one_le` and `Complex.abs_arg_le_pi`. Elsewhere the difference vanishes. `Phase.sample_sub_sq_le` bounds the intersection term by $\pi^2(t-s)^2\mathbf 1_{p(t)}$. Integrating gives the estimate `Phase.norm_sub_sq_le`

$$
\|q_t-q_s\|_2^2\le |p(t)\triangle p(s)|+\pi^2|t-s|^2
\qquad(s,t\in I).
$$

The first measure is finite since both sets have mass one. No bound on the measure of the union over **all** times is required. Taking square roots gives continuity. For a path of wavelet sets, `lift_tiles` applies the inverse Plancherel isometry, retaining the same estimate for $\gamma(t)=\mathcal F^{-1}q_t$. At every time it proves $\gamma(t)\in\mathcal W$, $|\widehat{\gamma(t)}|=\mathbf 1_{p(t)}$ a.e. and $\dim_{\gamma(t)}=d_{p(t)}$ a.e.

Two specializations explain the remarks at lines 931–936 and 1025.

- On a fixed tile $E$, `tile_realized` constructs $\mathcal F^{-1}\mathbf 1_E$. `fixed_tile` connects all phases with this modulus. The paper removes an initial phase $\omega=e^{i\theta}$, $|\theta|\le\pi$, by $e^{i(1-s)\theta}\mathbf 1_E$, $0\le s\le1$. The relative argument in Lean gives the same endpoints and dimension, allowing the other half-circle at a branch cut. The paper further says that on an MSF input the sinc deformation preserves the coordinate spaces and the phase, so the path is constant and every MSF wavelet can occur as an endpoint. [`Realizes.signal_constant`](../Supplement.lean) verifies this stationarity. The same file packages the path to an indicator wavelet as `path_to_indicator`.
- Taking both endpoint phases to be one gives the indicator case called $s$-elementary in the paper. The unrestricted set path and this specialization recover the connectivity result attributed to Speegle (1999), Theorem 2.5 and Corollary 2.6. The proof constructs its own paths without assuming Speegle's theorem. The existence of an MSF representative for an occurring dimension is credited in §4 to Bownik, Rzeszotnik and Speegle (2001), Corollary 4.3, with Arambašić, Bakić and Rajić (2010) also cited.

### From the two MSF joins to the introductory statements

[MSFConnectivity.lean](../Wavelets/MSFConnectivity.lean) works with `MSFd d = MSF ∩ Wd d`. A prescribed $d$ is an arbitrary function $\mathbb R\to[0,\infty]$. Equality with it is a.e. on $\mathbb R$. There is no extra continuity or boundedness assumption on $d$.

- For `msf_fixed_join`, convert both endpoint dimensions to the dimensions of their tiles. Apply `fixed_bridge` and `joined_over_tiles`. This gives a path in `MSFd d`. Its nonempty instances are path connected by `msf_fixed_connected`.
- For `msf_join`, realize the intermediate tile $G$ by `tile_realized`. Lift the reduction path with the prescribed initial phase and that intermediate vector. Join the intermediate vector to the target by `msf_fixed_join` with dimension $d_F$. Concatenation stays in `MSF`.
- Nonemptiness is explicit. [Shannon.lean](../Wavelets/Shannon.lean) uses $[-1,-1/2)\cup[1/2,1)$. The integer tiling is exact and the dyadic tiling holds away from zero. `msf_nonempty`, `msf_connected` and `wavelets_nonempty` give witnesses for the relevant nonempty sets.

Finally, lines 1162–1164 take two arbitrary wavelets. Apply `Wavelets.deformation` from [Deformation.lean](../Wavelets/Deformation.lean) to each one. It joins any $\psi\in\mathcal W$ to some $\chi\in\mathrm{MSF}$ within $\mathcal W_{\dim_\psi}$. Join the two MSF endpoints as above and reverse the second deformation. The three pieces lie in $\mathcal W$, giving Theorem 1. If both original wavelets belong to $\mathcal W_d$, choose the fixed-dimension middle piece. All three pieces then lie in $\mathcal W_d$, giving Theorem 2 for every occurring $d$. Occurrence means precisely $(\mathcal W_d\ne\varnothing)$ and supplies its required witness. The MSF joins are intermediate results. The two introductory statements quantify over all wavelets.

## Sources for the exchange arguments

The following references and locations follow the bibliography and attributions in the supplied TeX. They identify the mathematical antecedents. The Lean arguments above use proved declarations in this project and in Mathlib.

- Lj. Arambašić, D. Bakić and R. Rajić, [Dimension functions, scaling sequences, and wavelet sets](https://doi.org/10.4064/sm198-1-1), 2010.
- M. Bownik, Z. Rzeszotnik and D. Speegle, [A characterization of dimension functions of wavelets](https://doi.org/10.1006/acha.2000.0327), 2001.
- E. J. Ionascu, D. R. Larson and C. M. Pearcy, [On wavelet sets](https://doi.org/10.1007/BF02479674), 1998.
- D. R. Larson, [Unitary systems and wavelet sets](https://doi.org/10.1007/978-3-7643-7778-6_14), 2007.
- Z. Rzeszotnik and D. Speegle, [On wavelets interpolated from a pair of wavelet sets](https://doi.org/10.1090/S0002-9939-02-06416-X), 2002.
- D. M. Speegle, [The $s$-elementary wavelets are path-connected](https://doi.org/10.1090/S0002-9939-99-04555-4), 1999.
