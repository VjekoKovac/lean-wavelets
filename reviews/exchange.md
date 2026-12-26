# Independent AI review of the fixed-dimension exchange

The theorem `Wavelets.Exchange.fixed_bridge` provides an actual path ending at the prescribed set $F$. Both tilings and the almost-everywhere dimension constraint hold at each time. I found no omitted layer, exceptional-set assumption or gap at the final parameter.

I reviewed `Exchange*.lean` and `Glue.lean` against §5, Steps 1–3 of the proposition labelled `prop:msf-bridge`. I am a separate AI reviewer from the agents who implemented these modules. My own work includes the reduction from the unrestricted case, the phase lift and several analytic modules. This review concerns the fixed-dimension set path, independently of the reduction and lift. It carries no human endorsement.

## Proof checks

1. **Definitions and null sets.** The translation and dilation sums count representatives with multiplicity over all integers. The scaling set $S_E$ in the paper is `core E`, formed from the strictly negative scales. `IsWaveletSet.core_dimension` proves that its integer periodization agrees almost everywhere with the double sum starting at exponent one. Each tile and its core have measure one. The argument uses measurable representatives and imposes the tiling identities only almost everywhere. `per_congr`, `dyadic_congr` and `dimSum_congr` justify substitutions on conull sets.
2. **The exchange.** `exchange_preserves` removes $T$ and $2^L A$ from $E$ and inserts $A$ and $2^L T$. The two removed pieces must be disjoint. The proof first counts the inserted pieces and the remainder with multiplicity. Periodization one forces their union to have multiplicity one almost everywhere. Integer shifts stay integral after multiplication by $2^L$. `Matched.dimension_balance` iterates the identity $d_{2E}=\operatorname{per}(\mathbf 1_E)+d_E$ and avoids subtracting potentially infinite sums. `exchange_gain` proves the required inclusion for the new core directly. Its use of $L>0$ agrees with the layer numbering $L=j+1$.
3. **Continuous motion of a layer.** The measurable injection comes from a countable search for an integer shift. Restricting it to a moving subset preserves injectivity and gives a measurable image. The cutoff $(\arctan x+\pi/2)/\pi$ lies strictly between zero and one and is injective. For each fixed time the exceptional cutoff level and its images have measure zero. The initial and final tiles together dominate the entire elementary path, allowing dominated convergence. The resulting parametrization establishes continuity. The constant-speed identity in the manuscript refers to its quantile parametrization and is not claimed for these cutoffs.
4. **Cover and gain.** A frequency can belong to several admissible layers in `ExchangeLayer`. This differs from the partition in the paper, but `layer_cover` needs only a cover up to null sets. Equality and almost-everywhere finiteness of the two core periodizations give a match. Each layer has measure at most $2^{-(j+1)}$ by injection into the corresponding shrunken tile. The largest layer therefore exists, including the case in which all layer measures vanish. Its gain bounds the measure of every individual layer at that step.
5. **Convergence.** For a fixed layer index, successive gains sum to at most one. Dominated convergence with the geometric bound, followed by countable subadditivity, gives $|E_n\cap S_F|\to0$ even when the layers overlap. `local_error_limit` inducts on the number of doublings of the initial core. The induction begins because $S_{E_0}\cap S_F$ persists at every stage. The increasing dilates exhaust almost every point, and $|S_F|=1$ gives the global limit. The estimate $|E\triangle F|\le6|S_F\setminus S_E|$ is equivalent to the paper's $3|S_E\triangle S_F|$ bound because the two cores have equal mass.
6. **Joining the paths.** Agreement with the target core is preserved throughout each exchange. The preceding estimate consequently controls the supremum of the error during each entire step. `glue_sets` uses the intervals $[1-2^{-n},1-2^{-(n+1)}]$. It proves continuity at shared endpoints by matching the adjacent paths and at time one by the uniform error bound. No summability of path lengths is required.

The file introductions explain the changes to the cutoff and to the layer selection. The distinction between an exact set endpoint and an almost-everywhere dimension equality is clear in the final statement.

## Independent Lean checks

I ran `lake env lean ../AuditExchangePhase.lean` from the repository root with Lean 4.35.0. The temporary example uses the paper's periodization of the scaling set for both the hypothesis and the conclusion.

```lean
import Wavelets.ExchangeBridge
namespace Wavelets.Exchange
open Filter MeasureTheory
open scoped ENNReal symmDiff unitInterval Topology

example {E F : Set ℝ} (hE : IsWaveletSet E) (hF : IsWaveletSet F)
    (hd : per (ind (core E)) =ᵐ[volume] per (ind (core F))) :
    ∃ p : I → Set ℝ, p 0 = E ∧ p 1 = F ∧
      (∀ t, IsWaveletSet (p t) ∧ per (ind (core (p t))) =ᵐ[volume] per (ind (core E))) ∧
      (∀ t, Tendsto (fun s => volume (p s ∆ p t)) (𝓝 t) (𝓝 0)) := by
  obtain ⟨p,h₀,h₁,h,hc⟩ := fixed_bridge hE hF
    (hE.core_dimension.trans (hd.trans hF.core_dimension.symm))
  exact ⟨p,h₀,h₁,fun t => ⟨(h t).1,
    (h t).1.core_dimension.symm.trans ((h t).2.trans hE.core_dimension)⟩,hc⟩

#print axioms IsWaveletSet.core_dimension
#print axioms exchange_preserves
#print axioms exchange_path
#print axioms exchange_step
#print axioms boundary_limit
#print axioms global_error_limit
#print axioms wavelet_error_bound
#print axioms Wavelets.glue_sets
#print axioms fixed_bridge
end Wavelets.Exchange
```

```text
'Wavelets.Exchange.IsWaveletSet.core_dimension' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wavelets.Exchange.exchange_preserves' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wavelets.Exchange.exchange_path' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wavelets.Exchange.exchange_step' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wavelets.Exchange.boundary_limit' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wavelets.Exchange.global_error_limit' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wavelets.Exchange.wavelet_error_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wavelets.glue_sets' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wavelets.Exchange.fixed_bridge' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The command exited with status 0. These reports concern the displayed declarations at review time. Full-solution axiom and comparator checks are separate.
