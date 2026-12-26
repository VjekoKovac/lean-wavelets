module

public import Wavelets.ReductionReturn

/-! # Reduction of the unrestricted bridge to a fixed dimension

The first-return matching gives an injection of representatives separately
in almost every translation class. This yields an inequality of periodizations.
Their integrals over a period are equal and finite, so the inequality is equality
almost everywhere. No measurable choice of the fiberwise injections is required.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal symmDiff unitInterval Topology

namespace Wavelets.Exchange

variable {E F : Set ℝ}

namespace Reduction.Data

theorem per_le (d : Data E F) :
    per (ind (core (d.G 1))) ≤ᵐ[volume] per (ind (core F)) := by
  have ht : ∀ᵐ x : ℝ ∂volume, ∀ k : ℤ, x + k ∈ core (d.G 1) →
      ∃ y, d.Match (x + k) y :=
    ae_all_iff.mpr fun k =>
      (measurePreserving_add_right volume (k : ℝ)).quasiMeasurePreserving.ae d.ae_match
  filter_upwards [ht] with x hx
  let f := fun k : ℤ => ind (core (d.G 1)) (x + k)
  let g := fun k : ℤ => ind (core F) (x + k)
  have he (k : Function.support f) : ∃ n : ℤ, d.Match (x + k.val) (x + n) := by
    have hk : x + k.val ∈ core (d.G 1) := by
      by_contra hn
      exact k.property (indicator_of_notMem hn _)
    obtain ⟨y,hy⟩ := hx _ hk
    obtain ⟨l,hl⟩ := hy.translation
    exact ⟨k.val+l, by rw [Int.cast_add,← add_assoc,← hl]; exact hy⟩
  choose i hi using he
  have hinj : Function.Injective i := by
    intro k l heq
    have h := hi k
    rw [heq] at h
    exact Subtype.ext (Int.cast_injective (add_left_cancel (h.unique (hi l))))
  change ∑' k, f k ≤ ∑' k, g k
  rw [← tsum_subtype_eq_of_support_subset (Subset.rfl : Function.support f ⊆ Function.support f)]
  refine (ENNReal.tsum_le_tsum ?_).trans (ENNReal.tsum_comp_le_tsum_of_injective hinj g)
  intro k
  have hk := (hi k).in_target
  by_cases h : x + k.val ∈ core (d.G 1) <;> simp [g,f,ind,hk,h]

theorem dimension_eq (d : Data E F) : dimension (d.G 1) =ᵐ[volume] dimension F := by
  have hg := d.G_isWaveletSet 1
  have h₁ := (integral_per (measurable_core hg.measurable)).trans hg.volume_core
  have h₂ := (integral_per (measurable_core d.f.measurable)).trans d.f.volume_core
  have h := ae_eq_of_ae_le_of_lintegral_le (ae_restrict_of_ae d.per_le)
    (h₁.trans_ne ENNReal.one_ne_top)
    (measurable_per (measurable_core d.f.measurable)).aemeasurable (h₂.trans_le h₁.symm.le)
  refine hg.core_dimension.trans (EventuallyEq.trans ?_ d.f.core_dimension.symm)
  have ht : ∀ᵐ x : ℝ ∂volume, ∀ k : ℤ, x + k ∈ Ico (0 : ℝ) 1 →
      per (ind (core (d.G 1))) (x + k) = per (ind (core F)) (x+k) :=
    ae_all_iff.mpr fun k => (measurePreserving_add_right volume (k : ℝ)).quasiMeasurePreserving.ae
      ((ae_restrict_iff' measurableSet_Ico).mp h)
  filter_upwards [ht] with x hx
  have he := hx (-⌊x⌋) (by
    rw [Int.cast_neg, ← sub_eq_add_neg]
    exact ⟨Int.fract_nonneg x, Int.fract_lt_one x⟩)
  rwa [per_periodic,per_periodic] at he

end Reduction.Data

/-- Starting at E, exchange a continuously varying union of orbits to reach a
wavelet set whose dimension agrees with that of F. -/
theorem reduce_bridge (hE : IsWaveletSet E) (hF : IsWaveletSet F) :
    ∃ p : I → Set ℝ, p 0 = E ∧ (∀ t, IsWaveletSet (p t)) ∧
      (∀ t, Tendsto (fun s => volume (p s ∆ p t)) (𝓝 t) (𝓝 0)) ∧
      dimension (p 1) =ᵐ[volume] dimension F := by
  obtain ⟨d⟩ := Reduction.data_exists hE hF
  exact ⟨d.G, d.G_zero, d.G_isWaveletSet, d.G_continuous, d.dimension_eq⟩

end Wavelets.Exchange
