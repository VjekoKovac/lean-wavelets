# Independent AI proof review of the MSF lift and unrestricted reduction

**Finding.** I found no missing hypothesis in the phase lift or the reduction to a common dimension. The two arguments give the required MSF joins when combined with the fixed-dimension bridge. The proof of the general wavelet-to-MSF deformation is outside this review.

I am an AI reviewer distinct from the agents who implemented the phase lift and the unrestricted reduction. I wrote the fixed-dimension exchange files and several analytic modules, including `Averaging`, `Spectral`, `Dimension` and `Multiplier`. Parts of the reduction rely on my helpers for cores, cuts and continuity in measure. My review of those dependencies is not independent. This is a source review with Lean declaration checks, without a claim of human review.

## Phase lift

I compared `PhaseDefs.lean`, `Phase.lean`, `Bridge.lean`, and the joins in `MSFConnectivity.lean` with the phase formulas at the end of §4 and the opening of §5.

- The proof uses the principal relative argument of the two normalized endpoint values, extending each phase to one where the endpoint vanishes. A periodic extension would also work. The sufficient tile-to-wavelet theorem accepts any measurable phase of modulus one on the tile, so periodicity of the extension is unnecessary.
- The endpoint identities are equalities in $L^2$ obtained from almost-everywhere equalities. The bound is $\|\gamma(t)-\gamma(s)\|_2^2\le |E(t)\triangle E(s)|+\pi^2|t-s|^2$. The square on $\pi$ and the coefficient one on the symmetric difference agree with the source. `norm_sub_sq_le` uses that each tile has measure one, with no bound on the measure of the union over all times.
- `lift_tiles` applies the inverse Plancherel isometry and records the dimension formula at every time. `msf_fixed_join` composes the a.e. dimension identities in the correct direction at both endpoints. `msf_join` first realizes the final tile of the unrestricted reduction, then uses a fixed-dimension join to the prescribed endpoint. The resulting unrestricted path stays within the MSF class.

## Unrestricted exchange

I compared `ReductionOrbit.lean`, `ReductionData.lean`, `ReductionTiles.lean`, `ReductionReturn.lean`, and `Reduction.lean` with the reduction near the end of §5.

1. `good` intersects conull sets over integer dyadic exponents and rational intercepts. This countable family contains the required integer shifts and dyadic pullbacks. On it, `data_exists` constructs actual bijections between the cleaned tiles and extends the return transformation by the identity outside. This justifies using unique representatives on later iterations.
2. The selector `W` consists of visits with no earlier visit to the negative-prefix set $D$. The proof deals directly with the missed subset of $D$. Each missed point has an earlier missed visit, and the least earlier return gives a cover by images of disjoint first-return domains. On each affine piece the return exponent is at most $-1$, giving contraction by at most $1/2$. Finiteness of the initial tile's measure makes the resulting inequality force zero measure. This replaces the manuscript's iteration of the contraction estimate.
3. Saturation is expressed through equality of two nonnegative iterates. Injectivity makes the cutoff unique on each selected orbit. For fixed time the exceptional saturation is countable. The additional image under the dyadic representative map is countable as well. The symmetric differences lie in the two original tiles' union. The proof consequently handles both endpoints and all intermediate times by dominated convergence.
4. `translation` and `dilation` verify both tilings after each switch. The exponent in `core_criterion` satisfies a strict inequality, excluding the representative itself from the negative part of its orbit.
5. The first-return argument uses an inductive trail of exponent coordinates. At each step $r\ge j(y)$ ensures that $2^{r-j(y)}$ multiplies the integer translation by an integer. A switched starting point already has target exponent below the cut. For an unswitched starting point outside the missed set, a nonnegative prefix sum forces termination. Injectivity and the sign of the exponent after a step establish uniqueness of the starting point even for trails of different lengths.
6. The matching injects representatives in each relevant translation class. This proves an inequality of periodizations. Their integrals over a period are both one, so equality holds almost everywhere and extends by periodicity. This approach avoids needing a measurable global choice of the fiberwise injections. The conclusion of `reduce_bridge` identifies the terminal **dimension** with the target dimension. The subsequent fixed-dimension join supplies the actual target.

## Declaration checks

I ran `lake env lean ../ReductionAudit.lean` on the following temporary file against the available project build. It imports the proof modules only.

```lean
import Wavelets.MSFConnectivity
#print axioms Wavelets.phase_lift_estimate
#print axioms Wavelets.lift_tiles
#print axioms Wavelets.Exchange.reduce_bridge
#print axioms Wavelets.msf_join
#print axioms Wavelets.msf_fixed_join
#print axioms Wavelets.wavelets_nonempty
#print axioms Wavelets.msf_connected
#print axioms Wavelets.msf_fixed_connected
```

The command exited successfully and printed the following.

```text
'Wavelets.phase_lift_estimate' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wavelets.lift_tiles' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wavelets.Exchange.reduce_bridge' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wavelets.msf_join' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wavelets.msf_fixed_join' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wavelets.wavelets_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wavelets.msf_connected' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wavelets.msf_fixed_connected' depends on axioms: [propext, Classical.choice, Quot.sound]
```

These reports concern the displayed declarations at review time. They do not establish the final commit's reproducibility, the top-level comparator result, or the correctness of every ancillary remark in the manuscript.
