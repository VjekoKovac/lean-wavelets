module

public import Wavelets.ExchangeConvergence
public import Wavelets.Glue

/-!
## The fixed-dimension wavelet-set bridge

Steps 1–3 of the proposition labelled msf-bridge in §5 of
*Wavelets Connectivity Problem*. All sets are measurable representatives.
The two tilings, and equality of dimension functions, hold almost everywhere.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal symmDiff unitInterval Topology

namespace Wavelets.Exchange

/-- Two wavelet sets with the same dimension function admit a continuous
path of wavelet sets with that dimension, in the symmetric difference metric. -/
theorem fixed_bridge {E F : Set ℝ} (hE : IsWaveletSet E) (hF : IsWaveletSet F)
    (hd : dimension E =ᵐ[volume] dimension F) :
    ∃ p : I → Set ℝ, p 0 = E ∧ p 1 = F ∧
      (∀ t, IsWaveletSet (p t) ∧ dimension (p t) =ᵐ[volume] dimension E) ∧
      (∀ t, Tendsto (fun s => volume (p s ∆ p t)) (𝓝 t) (𝓝 0)) := by
  let X := {B : Set ℝ // IsWaveletSet B ∧ dimension B =ᵐ[volume] dimension E}
  let x₀ : X := ⟨E, hE, EventuallyEq.rfl⟩
  choose p hp0 hp hc hm hg using (fun x : X => exchange_step x.property.1 hF)
  let next : X → X := fun x => ⟨p x 1, (hp x 1).1, (hp x 1).2.trans x.property.2⟩
  let u := fun n => next^[n] x₀
  let U := fun n => (u n).val
  have hn (n : ℕ) : U (n+1) = p (u n) 1 := by
    change (next^[n.succ] x₀).val = _
    rw [Function.iterate_succ_apply']
  have hU (n : ℕ) : IsWaveletSet (U n) := (u n).property.1
  have hdim (n : ℕ) : dimension (U n) =ᵐ[volume] dimension F :=
    (u n).property.2.trans hd
  have hmon : Monotone fun n => core (U n) ∩ core F := by
    refine monotone_nat_of_le_succ fun n => ?_
    rw [hn]
    exact hm (u n) 1
  have hgain (n k : ℕ) : volume (core (U n) ∩ core F) + volume (layer (U n) F k) ≤
      volume (core (U (n+1)) ∩ core F) := by
    rw [hn]
    exact hg (u n) k
  have hR := boundary_limit hF hU hdim hgain
  have herr := global_error_limit hE hF (fun n => hmon (Nat.zero_le n)) hR
  have hcst := ENNReal.Tendsto.const_mul (a := 6) herr (Or.inr ENNReal.ofNat_ne_top)
  rw [mul_zero] at hcst
  have hlim : Tendsto (fun n => ⨆ t, volume (p (u n) t ∆ F)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hcst
      (fun _ => bot_le) fun n => iSup_le fun t => ?_
    have hsub : core F \ core (p (u n) t) ⊆ core F \ core (U n) :=
      fun _ hx => ⟨hx.1, fun h => hx.2 (hm (u n) t ⟨h, hx.1⟩).1⟩
    exact (wavelet_error_bound (hp (u n) t).1 hF).trans
      (mul_le_mul_right (measure_mono hsub) _)
  have he (n : ℕ) : p (u n) 1 = p (u (n+1)) 0 := (hn n).symm.trans (hp0 _).symm
  obtain ⟨q, hq0, hq1, hq, hrange⟩ := Wavelets.glue_sets (fun n => p (u n)) F he
    (fun n => hc (u n)) hlim
  refine ⟨q, hq0.trans (hp0 x₀), hq1, ?_, hq⟩
  intro t
  rcases hrange t with ht|⟨n,s,ht⟩
  · rw [ht]
    exact ⟨hF, hd.symm⟩
  · rw [ht]
    exact ⟨(hp (u n) s).1, (hp (u n) s).2.trans (u n).property.2⟩

end Wavelets.Exchange
