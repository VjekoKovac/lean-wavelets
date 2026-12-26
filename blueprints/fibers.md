# Deforming the finite-dimensional fibers

Sections 3 and 4 of *Wavelets Connectivity Problem* reduce part of the proof to a pair of finite-dimensional subspaces whose dimensions differ by one. The ambient sequence space is infinite dimensional. The key issue is to obtain a continuous **unit vector**, including its phase at the limiting parameter. A continuous family of lines alone would leave the phase undetermined.

The Lean names below are in `Wavelets.Fiber` unless qualified. `Wavelets.H` is complex $L^2(\mathbb R)$ with Lebesgue measure. `Wavelets.Fiber.H` is $\ell^2(\mathbb Z,\mathbb C)$. The formalization specializes the paper's general ordered-basis argument to this sequence space.

## Section 3 on one fiber

### Ordered coordinates and triangular columns

Fix a bijection $\sigma:\mathbb N\to\mathbb Z$ and write $e_k$ for the unit vector at integer label $k$. Position $0$ in Lean corresponds to position $1$ in the paper. For $0\ne x\in H=\ell^2(\mathbb Z,\mathbb C)$ and a complex subspace $J\subseteq H$ put

$$
m(x)=\min\{p\in\mathbb N:x_{\sigma(p)}\ne0\},\qquad
M(J)=\{m(x):x\in J,\ x\ne0\}.
$$

In [FinitePivot.lean](../Wavelets/FinitePivot.lean), `pivots` records positions. If $J$ is finite dimensional of dimension $r$, then $|M(J)|=r$. At each $p\in M(J)$ choose $v_p\in J$ with coordinate $1$ at $\sigma(p)$ and coordinates $0$ at every earlier position. Every such family is a basis of $J$, including the empty family for $J=0$.

The proof of `triangular_independent` takes the earliest active column in a finite relation. In the reverse direction, restriction to pivot coordinates is injective by `separated`. This gives `ncard_pivots` and `triangular_basis`. Also $J\subseteq F$ implies $M(J)\subseteq M(F)$, and if $F=J+\mathbb C u$ with $u\notin J$, then $M(F)\setminus M(J)$ consists of a single position by `extra_pivot`.

### Why the projections vary continuously

For bases of two subspaces $J,K$ of the same dimension $r\ge1$, the paper gives a quantitative bound. If $X,Y:\mathbb C^r\to H$ have the respective basis columns $x_i,y_i$, and $s_{\min}(Y)=\min_{\|c\|=1}\|Yc\|>0$, then

$$
\|P_J-P_K\|=\|(I-P_J)P_K\|
\le \frac{\|X-Y\|}{s_{\min}(Y)}
\le \frac{\big(\sum_{i=1}^r\|x_i-y_i\|^2\big)^{1/2}}{s_{\min}(Y)}.
$$

Here $P_J$ denotes orthogonal projection. An orthonormal reference basis gives $s_{\min}(Y)=1$.

[FiniteProjection.lean](../Wavelets/FiniteProjection.lean) proves the continuity consequence directly. When a column $x$ is adjoined to $J$, the new projector is

$$
P_{J+\mathbb C x}=P_J+P_{\mathbb C(x-P_Jx)}.
$$

The second term is zero for a zero residual. The projector onto the line of a nonzero vector $v$ depends continuously on $v$ in operator norm by the formula $z\mapsto v\langle v,z\rangle/\|v\|^2$. Induct over the finitely many columns. Linear independence of the limiting family makes each limiting residual nonzero. Thus `tendsto_projection` gives operator-norm convergence of the projections whenever the columns converge to an independent family and span the prescribed subspaces. Lean does not require independence of the approximating families for this step. The separate singular-value inequalities are outside the formalized claims.

### The diagonal flow and the limiting coordinate space

[FiniteFlow.lean](../Wavelets/FiniteFlow.lean) defines `Weights` with $a_k\in(0,1]$ for each integer $k$ and $a_{\sigma(p)}$ strictly decreasing in $p$. Define

$$
(A_t x)_k=a_k^t x_k,\quad J_t=A_tJ\quad (0\le t<\infty),
\qquad J_\infty=\operatorname{span}\{e_{\sigma(p)}:p\in M(J)\}.
$$

At every finite time $A_t$ is an injective contraction, $A_0=I$, and $A_t x$ varies continuously in norm for fixed $x$. To understand the image of the subspace even when some columns tend to zero, use the rescaled columns

$$
x_p(t)=a_{\sigma(p)}^{-t}A_tv_p
=e_{\sigma(p)}+\sum_{j>p}
\left(\frac{a_{\sigma(j)}}{a_{\sigma(p)}}\right)^t
(v_p)_{\sigma(j)} e_{\sigma(j)}.
$$

Each ratio is in $(0,1)$. The coordinate magnitudes are bounded by those of $v_p$. The squared differences are dominated by $4|(v_p)_k|^2$, which is summable. Mathlib's dominated convergence theorem for series gives `Weights.scaled_tendsto`, with limit $e_{\sigma(p)}$.

[FiniteDiagonal.lean](../Wavelets/FiniteDiagonal.lean) now gives the following conclusions for finite-dimensional $J$.

- `Weights.finrank_deform` and `finrank_terminal` preserve $r$ at finite and infinite times.
- `Weights.continuous_projection` and `Weights.projection_limit` prove the operator-norm continuity of $P_{J_t}$ on $[0,\infty]$.
- `first_axis_iff` gives $e_{\sigma(0)}\in J_\infty$ exactly when some $v\in J$ has $v_{\sigma(0)}\ne0$.
- `Weights.deform_mono` and `terminal_mono` preserve inclusions of subspaces.

The paper also bounds the endpoint error by

$$
\|P_{J_t}-P_{J_\infty}\|
\le\left(\sum_{p\in M(J)}
 \left(\frac{a_{\sigma(p+1)}}{a_{\sigma(p)}}\right)^{2t}
 \|v_p-e_{\sigma(p)}\|^2\right)^{1/2}.
$$

In the paper's finite ambient case the last position is omitted. Lean uses convergence without this rate. No common lower bound on weight ratios or uniform upper bound strictly below one is assumed.

### The new coordinate and its phase

Let $u\notin J$, $F=J+\mathbb C u$, and $\{p\}=M(F)\setminus M(J)$. The finite-time residual and its normalization are

$$
r_t=(I-P_{J_t})A_tu,\qquad
u_t=\frac{r_t}{\|r_t\|}.
$$

Injectivity of $A_t$ gives $r_t\ne0$. In [FiniteSection.lean](../Wavelets/FiniteSection.lean), `Weights.unitSection_span` gives $F_t\cap J_t^\perp=\mathbb C u_t$ and `Weights.continuous_section` proves continuity. If $u\perp J$ and $\|u\|=1$, then $u_0=u$.

The paper writes $u=v+cw$ with $v\in J$ and $w$ triangular at $p$. Its limiting phase is $c/|c|$. Lean's `extra_representative` instead writes the triangular vector as $w=v'+c'u$ with $v'\in J$ and $c'\ne0$. Thus $c=(c')^{-1}$. The term $A_tv'$ lies in $J_t$ and disappears in the residual. As $t\to\infty$,

$$
a_{\sigma(p)}^{-t}r_t\longrightarrow (c')^{-1}e_{\sigma(p)},\qquad
u_t\longrightarrow \frac{(c')^{-1}}{|(c')^{-1}|}e_{\sigma(p)}.
$$

The rescaling is positive. Consequently `Weights.section_limit` determines the phase of the actual vector. The paper illustrates this with $A_t=\operatorname{diag}(2^{-t},4^{-t})$, $J=\mathbb C(1,1)$, $u=(1,-1)/\sqrt2$. For $b=2^{-t}$ the result is $u_t=(b,-1)/\sqrt{1+b^2}$ with limit $-e_2$ in its indexing. The example and figure are illustrative and have no separate Lean declaration.

## Section 4 on the family of fibers

### Initial data and weights

Take $\psi\in\mathcal W_d$, put $f=\widehat\psi$, and use $B=[-1/2,1/2)$ with restricted Lebesgue measure. [FiniteIsometry.lean](../Wavelets/FiniteIsometry.lean) gives a unitary map on the frequency side,

$$
U:L^2(\mathbb R)\longrightarrow L^2(B,\ell^2(\mathbb Z)),\qquad
(Uf)(\xi)_k=f(\xi+k)
$$

for every $k\in\mathbb Z$ at almost every $\xi\in B$. The paper's $\mathcal T$ is $U\mathcal F$. The half-open translates of $B$ partition the line. Their disjointness and coverage give the norm identity and an inverse assembled by measurable pieces. The sequence is extended by zero at exceptional points where it is not square summable.

The initial core and its dilate give fibers $J(\xi)\subset F(\xi)$ with

$$
\dim J(\xi)=d(\xi)<\infty,\qquad
u(\xi)=(Uf)(\xi),\quad \|u(\xi)\|=1,\quad
F(\xi)=J(\xi)\oplus\mathbb C u(\xi)
$$

almost everywhere. The underlying rank calculation in [FiniteTrace.lean](../Wavelets/FiniteTrace.lean) works for any fiber with orthogonal projection. For a Hilbert basis $(b_i)_{i\in I}$ of its range, exchange two nonnegative sums to obtain

$$
\sum_{k\in\mathbb Z}\|P_J e_k\|^2
=\sum_{i\in I}\sum_{k\in\mathbb Z}|(b_i)_k|^2
=\sum_{i\in I}1.
$$

Finiteness forces $I$ finite and the sum equals the rank. See `trace_rank` and its application in [Dimension.lean](../Wavelets/Dimension.lean).

The weights for almost every base frequency are $a_k=h(\xi+k)$, where $h(y)=|\sin(\pi y)/(\pi y)|$ for $y\ne0$ and $h(0)=1$. By [FiniteSinc.lean](../Wavelets/FiniteSinc.lean), whenever $0<|\xi|<1/2$,

$$
a_k=\frac{|\sin(\pi\xi)|}{\pi|\xi+k|}.
$$

The decreasing orders are $0,-1,1,-2,2,\ldots$ for $\xi>0$ and $0,1,-1,2,-2,\ldots$ for $\xi<0$. Both start at label zero. [FiniteData.lean](../Wavelets/FiniteData.lean) uses one measurable exceptional set of base measure zero including the bad endpoints and frequencies. On that set `Field.of_ae` uses the zero core, $u=e_0$, and the weights and order at $\xi=1/4$. The input data on the conull set are unchanged.

### Measurability and preservation of the one-dimensional difference

[FiniteField.lean](../Wavelets/FiniteField.lean) assumes strongly measurable generators $v_n(\xi)$, $n\in\mathbb N$, spanning $J(\xi)$, a strongly measurable orthogonal unit vector $u(\xi)$ and measurable coordinate weights. The initial data are obtained in [Initial.lean](../Wavelets/Initial.lean). The finite-dimensional span is closed for each frequency. The assumption does not impose a common bound on its dimension.

The paper proves joint measurability of projection coefficients by approximation with the finite-valued times $2^{-n}\lfloor 2^n\min(t,n)\rfloor$. Lean constructs the projections directly. `stronglyMeasurable_prefix` uses the projection update on the first $n$ generators. Dependencies cause no problem since a zero residual adds zero. Increasing subspaces give pointwise strong convergence to the full projection. The same proof applies to the deformed generators. `Field.measurable_projection` allows both frequency and finite time to depend measurably on a parameter. `Field.measurable_moving` handles the normalized residual without selecting a measurable triangular basis.

[Moving.lean](../Wavelets/Moving.lean) defines `Wavelets.move` at all $t\in[0,\infty]$. At every parameter, `Wavelets.move_rank` preserves the core dimension and `Wavelets.move_detail` gives

$$
u_t(\xi)\in J_t(\xi)^\perp,\qquad
F_t(\xi)=J_t(\xi)\oplus\mathbb C u_t(\xi).
$$

Thus these fibers have dimensions $d(\xi)$ and $d(\xi)+1$ on the good set. At infinity the vector has the form $\omega(\xi)e_{p(\xi)}$, where $p(\xi)$ now denotes the integer label of the new pivot and $|\omega(\xi)|=1$. The endpoint is a limit of measurable sections. The identity $\{p=k\}=\{\xi: |(u_\infty(\xi))_k|=1\}$ gives measurable labels and evaluation at the label gives the measurable phase. See `Field.measurable_endpoint`, `Field.measurable_label`, `Field.measurable_phase` and `Field.measurable_vector`.

### Dilation at the infinite endpoint

Write $V_t$ and $W_t$ here for the global frequency subspaces with fibers $J_t$ and $F_t$. The paper passes the dilation identity to infinity by taking limits in the formula for the even and odd coordinates. [Limit.lean](../Wavelets/Limit.lean) uses orthogonal projections on the global $L^2$ space. Let $Dg(\eta)=2^{-1/2}g(\eta/2)$ on the frequency side. For the integer times $n\ge0$, assume $Dg\in W_n^\perp$ if and only if $g\in V_n^\perp$ for every $g$. Then `Wavelets.projection_D` gives

$$
P_{W_n}Dg=DP_{V_n}g.
$$

Suppose the projections preserve strong measurability of sections and the fiber projections converge in operator norm almost everywhere to the corresponding limiting projection. Then `Wavelets.projection_norm_limit` gives

$$
\|P_{V_n}g\|^2=\int_B\|P_{J_n(\xi)}(Ug)(\xi)\|^2\,d\xi
\longrightarrow\|P_{V_\infty}g\|^2.
$$

The integrable majorant is $\|(Ug)(\xi)\|^2$. The same argument applies to $W_n$ and $Dg$. Dilation preserves the norm, and vanishing of the projected norm characterizes membership in the orthogonal complement. Thus `Wavelets.dilation_limit` supplies the relation at infinity. [Deformation.lean](../Wavelets/Deformation.lean) verifies measurability and the convergence hypotheses for both fields. Because $J_\infty(\xi)\subseteq F_\infty(\xi)$, the resulting relation gives $V_\infty\subseteq W_\infty=DV_\infty$.

### Completeness of the positive dilates

The manuscript uses dense range of the multiplier at finite times and a pointwise spectral limit at infinity. [FiniteDensity.lean](../Wavelets/FiniteDensity.lean) proves the necessary density statement uniformly in the choice of parameter. The hypothesis on the comparison field $K(\xi)=J_t(\xi)$ is that every $v\in J(\xi)$ has a match $w\in K(\xi)$ with $w_0=v_0$ and $\|w\|\le\|v\|$. At finite times rescale $A_tv$ by $a_0^{-t}$, using that $a_0$ is maximal. At infinity take $v_0 e_0$, using `first_axis_iff` if $v_0\ne0$.

For $x\in K(\xi)^\perp$ and a vector $z$ supported on coordinate zero, `match_bound` gives

$$
\|x\|\le\|x-P_{J(\xi)}x\|+2\|x-z\|.
$$

Indeed $v=P_{J(\xi)}x$ and its match $w$ satisfy $\langle v-w,z\rangle=0$, $\langle w,x\rangle=0$ and $\|v-w\|\le2\|x\|$. This estimate needs no measurable choice of $w$.

Suppose all contractions $D^{-n}g$, $n\in\mathbb N$, have fibers orthogonal to $K$. If $g\ne0$, approximate $g$ in $L^2$ within $\varepsilon=\|g\|/4$ by a compactly supported function. After enough contractions its fibers occupy only coordinate zero. The contraction of $g$ is then also within $\varepsilon$ of its projection onto the original core, by completeness of the original wavelet. Applying the estimate in the section norm yields $\|g\|\le3\varepsilon$, a contradiction. This proves `density`.

### The continuous signal and the MSF endpoint

[FinitePath.lean](../Wavelets/FinitePath.lean) uses extended nonnegative real time and the continuous clock $t(s)=s/(1-s)$ for $0\le s<1$, $t(1)=\infty$. The path is

$$
\alpha(s)=\mathcal F^{-1}U^{-1}u_{t(s)}.
$$

For each fixed $t_0\in[0,\infty]$, the squared section distance has pointwise integrand $\|u_t(\xi)-u_{t_0}(\xi)\|^2\le4$ tending to zero. Since $|B|=1$, dominated convergence proves norm continuity including both endpoints. `Field.signal_start` gives $\alpha(0)=\psi$, and `Field.signal_end` gives the coordinate formula at $s=1$. Wavelet membership for every $s$ uses the separate reconstruction argument in `Wavelets.Realizes.wavelet`. Equality of the dimension functions follows from the ranks and `Wavelets.equal_dimension`.

The manuscript takes the tile $\bigcup_k(\{\xi\in B:p(\xi)=k\}+k)$. [FiniteMSF.lean](../Wavelets/FiniteMSF.lean) takes the measurable representative $E=\{\eta:|\widehat{\alpha(1)}(\eta)|=1\}$. The coordinate formula identifies these sets up to null sets. In particular $|\widehat{\alpha(1)}|=\mathbf 1_E$ almost everywhere, integer translates tile the line and $|E|=1$. Cross-scale orthogonality and one-scale completeness forbid a second representative on almost every dyadic orbit. If the dilates missed a set of positive measure, truncation to $[-n,n]$ for a suitable integer $n$ would give a nonzero indicator orthogonal to the entire wavelet basis. Hence the dyadic dilates cover as well. This proves `Field.signal_msf` conditional on the endpoint being a wavelet.

For the two introductory theorems the required conclusion is `Wavelets.deformation`. Each wavelet can be joined to an MSF wavelet within its own dimension class. The manuscript also asserts that this specific deformation is constant for MSF inputs and preserves the Schwartz class at finite times for Schwartz inputs. [`Realizes.signal_constant`](../Supplement.lean) proves stationarity, including the phase, and `path_to_indicator` uses the more general lifted path in [Bridge.lean](../Wavelets/Bridge.lean). The Schwartz assertion is outside both targets.
