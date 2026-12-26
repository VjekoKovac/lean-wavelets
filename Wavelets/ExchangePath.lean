module

public import Wavelets.Exchange
public import Mathlib.Topology.UnitInterval
import Mathlib.MeasureTheory.Integral.Indicator
import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
## A continuous elementary exchange

Following §5 of *Wavelets Connectivity Problem*, use a moving half-line
to switch any matched layer. We reparametrize by an arctangent cutoff.
This avoids choosing quantiles of a possibly disconnected measurable set.
The proof of continuity in symmetric difference uses dominated convergence.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal symmDiff unitInterval Topology

namespace Wavelets.Exchange

variable {E T A : Set ℝ} {L : ℕ}

/-- The mass of a measurable set is the integral of its periodization. -/
theorem integral_per (hE : MeasurableSet E) :
    (∫⁻ x in Ico (0 : ℝ) 1, per (ind E) x) = volume E := by
  let P (k : ℤ) := E ∩ Ico (k : ℝ) (k + 1)
  have hu : (⋃ k, P k) = E := by
    refine Subset.antisymm (iUnion_subset fun _ => inter_subset_left) ?_
    exact fun x hx => mem_iUnion.mpr ⟨⌊x⌋, hx, Int.floor_le x, Int.lt_floor_add_one x⟩
  have hd : Pairwise (Function.onFun Disjoint P) := by
    intro k j hkj
    exact disjoint_left.mpr fun _ hk hj => hkj
      ((Int.floor_eq_iff.mpr hk.2).symm.trans (Int.floor_eq_iff.mpr hj.2))
  have hm (k : ℤ) : MeasurableSet (P k) := hE.inter measurableSet_Ico
  unfold per
  rw [lintegral_tsum]
  · refine (tsum_congr (g := fun k => volume (P k)) ?_).trans
      ((measure_iUnion hd hm).symm.trans (congrArg volume hu))
    intro k
    let s := (fun x => x + (k : ℝ)) ⁻¹' E
    have hs : MeasurableSet s := hE.preimage (measurable_id.add_const _)
    have hpre : s ∩ Ico (0 : ℝ) 1 = (fun x => x + (k : ℝ)) ⁻¹' P k := by
      ext x
      simp only [s, P, mem_inter_iff, mem_preimage, mem_Ico]
      rw [add_comm (k : ℝ), le_add_iff_nonneg_left, add_lt_add_iff_right]
    have hi : (fun x => ind E (x + (k : ℝ))) = s.indicator (1 : ℝ → ℝ≥0∞) := by
      ext x
      by_cases hm : x + (k : ℝ) ∈ E <;> simp [ind, s, hm]
    rw [hi, lintegral_indicator_one hs, Measure.restrict_apply hs, hpre,
      measure_preimage_add_right]
  · intro k
    exact ((measurable_const.indicator hE).comp (measurable_id.add_const (k : ℝ))).aemeasurable

theorem IsWaveletSet.volume_eq_one (h : IsWaveletSet E) : volume E = 1 := by
  rw [← integral_per h.measurable,
    lintegral_congr_ae (g := fun _ => 1) (ae_restrict_of_ae h.translates)]
  simp [Real.volume_Ico]

theorem Matched.volume_eq (hm : Matched T A) (ht : MeasurableSet T) (ha : MeasurableSet A) :
    volume A = volume T := by
  rw [← integral_per ht, ← integral_per ha]
  exact lintegral_congr_ae (Eventually.of_forall hm.per_eq)

/-- A sufficient criterion for a path of sets to be continuous for symmetric difference. -/
theorem continuous_in_measure {p : I → Set ℝ} {B : Set ℝ}
    (hp : ∀ t, MeasurableSet (p t)) (hb : MeasurableSet B) (hf : volume B ≠ ∞)
    (hs : ∀ t, p t ⊆ B)
    (hc : ∀ t, ∀ᵐ x ∂volume, ∀ᶠ s in 𝓝 t, x ∈ p s ↔ x ∈ p t) (t : I) :
    Tendsto (fun s => volume (p s ∆ p t)) (𝓝 t) (𝓝 0) := by
  have hsub (s : I) : p s ∆ p t ⊆ B := by
    intro x h
    exact (mem_symmDiff.mp h).elim (fun h => hs s h.1) (fun h => hs t h.1)
  have hlim : ∀ᵐ x ∂volume, ∀ᶠ s in 𝓝 t, x ∈ p s ∆ p t ↔ x ∈ (∅ : Set ℝ) := by
    filter_upwards [hc t] with x hx
    filter_upwards [hx] with s hst
    simp [mem_symmDiff, hst]
  simpa only [measure_empty] using tendsto_measure_of_ae_tendsto_indicator (𝓝 t)
    MeasurableSet.empty (fun s => (hp s).symmDiff (hp t)) hb hf (Eventually.of_forall hsub) hlim

open Real in
def threshold (x : ℝ) : ℝ := (arctan x + π / 2) / π

theorem threshold_zero (x : ℝ) : 0 < threshold x :=
  div_pos (neg_lt_iff_pos_add.mp (Real.neg_pi_div_two_lt_arctan x)) Real.pi_pos

theorem threshold_one (x : ℝ) : threshold x < 1 := by
  rw [threshold, div_lt_iff₀ Real.pi_pos, one_mul]
  exact (add_lt_add_left (Real.arctan_lt_pi_div_two x) _).trans_eq (add_halves _)

theorem threshold_inj : Function.Injective threshold := by
  intro x y he
  exact Real.arctan_injective (add_right_cancel
    ((div_left_inj' Real.pi_pos.ne').mp he))

/-- The portion switched by time t. -/
def cut (T : Set ℝ) (t : I) : Set ℝ := T ∩ {x | threshold x ≤ (t : ℝ)}

theorem cut_zero (T : Set ℝ) : cut T 0 = ∅ := by
  ext x
  simp [cut, (threshold_zero x).not_ge]

theorem cut_one (T : Set ℝ) : cut T 1 = T := by
  ext x
  simp [cut, (threshold_one x).le]

theorem cut_subset (T : Set ℝ) (t : I) : cut T t ⊆ T := inter_subset_left

theorem measurable_cut (ht : MeasurableSet T) (t : I) : MeasurableSet (cut T t) := by
  have hc : Continuous threshold := (Real.continuous_arctan.add (continuous_const (y := Real.pi / 2))).div_const Real.pi
  exact ht.inter (measurableSet_le hc.measurable measurable_const)

theorem ae_cut_image {f : ℝ → ℝ} (hf : InjOn f T) (t : I) :
    ∀ᵐ x ∂volume, ∀ᶠ s in 𝓝 t, x ∈ f '' cut T s ↔ x ∈ f '' cut T t := by
  let Z := {y | threshold y = (t : ℝ)}
  have hz : Z.Subsingleton := fun _ hx _ hy => threshold_inj (Eq.trans hx (Eq.symm hy))
  have hnull : ∀ᵐ x ∂volume, x ∉ f '' Z := by
    simpa only [ae_iff, not_not, ofPred_mem_eq] using (hz.image f).countable.measure_zero volume
  filter_upwards [hnull] with x hx
  by_cases hx' : x ∈ f '' T
  · obtain ⟨y, hy, rfl⟩ := hx'
    have hmem (s : I) : f y ∈ f '' cut T s ↔ threshold y ≤ (s : ℝ) := by
      constructor
      · rintro ⟨z, hz', hzy⟩
        exact hf hz'.1 hy hzy ▸ (show threshold z ≤ (s : ℝ) from hz'.2)
      · exact fun h => ⟨y, ⟨hy, h⟩, rfl⟩
    have hne : threshold y ≠ (t : ℝ) := fun he => hx ⟨y, he, rfl⟩
    have hc : Tendsto (fun s : I => (s : ℝ)) (𝓝 t) (𝓝 (t : ℝ)) :=
      continuous_subtype_val.continuousAt
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · filter_upwards [hc.eventually (eventually_gt_nhds hlt)] with s h
      rw [hmem, hmem]
      exact iff_of_true h.le hlt.le
    · filter_upwards [hc.eventually (eventually_lt_nhds hgt)] with s h
      rw [hmem, hmem]
      exact iff_of_false h.not_ge hgt.not_ge
  · have hn (s : I) : x ∉ f '' cut T s := fun hs => hx' (image_mono (cut_subset T s) hs)
    exact Eventually.of_forall fun s => iff_of_false (hn s) (hn t)

/-- Continuous exchange of a whole layer. The same bijection is used throughout,
restricted at each time to the part of the layer below the moving cutoff. -/
theorem exchange_path (hE : IsWaveletSet E) (hT : MeasurableSet T) (ht : T ⊆ E)
    (ha : scale L A ⊆ E) (hd : Disjoint T (scale L A))
    {τ : ℝ → ℝ} (hτm : Measurable τ) (hτ : BijOn τ T A)
    (hshift : ∀ t ∈ T, ∃ k : ℤ, τ t = t + (k : ℝ)) :
    ∃ p : I → Set ℝ, p 0 = E ∧ p 1 = exchange E T A L ∧
      (∀ t, IsWaveletSet (p t) ∧ dimension (p t) =ᵐ[volume] dimension E) ∧
      (∀ t, Tendsto (fun s => volume (p s ∆ p t)) (𝓝 t) (𝓝 0)) ∧
      (∀ t, ∃ U V, U ⊆ T ∧ V ⊆ A ∧ p t = exchange E U V L) := by
  let p := fun t => exchange E (cut T t) (τ '' cut T t) L
  have hp0 : p 0 = E := by simp [p, cut_zero, exchange, scale]
  have hp1 : p 1 = exchange E T A L := by simp [p, cut_one, hτ.image_eq]
  have hp (t : I) : IsWaveletSet (p t) ∧ dimension (p t) =ᵐ[volume] dimension E := by
    have hct := cut_subset T t
    have hca : τ '' cut T t ⊆ A := (image_mono hct).trans hτ.mapsTo.image_subset
    have hsa : scale L (τ '' cut T t) ⊆ scale L A := image_mono hca
    have hi := hτ.injOn.mono hct
    have hcm := measurable_cut hT t
    exact exchange_preserves hE hcm (hcm.image_of_measurable_injOn hτm hi)
      (hct.trans ht) (hsa.trans ha) (hd.mono hct hsa)
      ⟨τ, hi.bijOn_image, fun y hy => hshift y (hct hy)⟩
  refine ⟨p, hp0, hp1, hp, continuous_in_measure (fun t => (hp t).1.measurable)
    (hE.measurable.union (hp 1).1.measurable) ?_ ?_ ?_, ?_⟩
  · exact (measure_union_lt_top (by rw [hE.volume_eq_one]; exact ENNReal.one_lt_top)
      (by rw [(hp 1).1.volume_eq_one]; exact ENNReal.one_lt_top)).ne
  · intro t
    rw [hp1]
    have hca : τ '' cut T t ⊆ A := (image_mono (cut_subset T t)).trans hτ.mapsTo.image_subset
    have hst : scale L (cut T t) ⊆ scale L T := image_mono (cut_subset T t)
    exact union_subset (sdiff_subset.trans subset_union_left)
      ((union_subset_union hca hst).trans (subset_union_right.trans subset_union_right))
  · intro t
    let d := fun x => (2 : ℝ) ^ L * x
    have hi : Function.Injective d := fun _ _ h => mul_left_cancel₀ (pow_ne_zero L two_ne_zero) h
    have hu : ∀ᵐ x ∂volume, ∀ᶠ s in 𝓝 t, x ∈ cut T s ↔ x ∈ cut T t := by
      simpa using ae_cut_image (T := T) Function.injective_id.injOn t
    have hsa : ∀ᵐ x ∂volume, ∀ᶠ s in 𝓝 t,
        x ∈ scale L (τ '' cut T s) ↔ x ∈ scale L (τ '' cut T t) := by
      simpa only [scale, image_image, d, Function.comp_def] using
        ae_cut_image (f := d ∘ τ) (hi.injOn.comp hτ.injOn (mapsTo_univ _ _)) t
    filter_upwards [hu, hsa, ae_cut_image hτ.injOn t, ae_cut_image (T := T) hi.injOn t]
      with x hx hx' hy hy'
    filter_upwards [hx, hx', hy, hy'] with s hs hs' ht' ht''
    change x ∈ scale L (cut T s) ↔ x ∈ scale L (cut T t) at ht''
    simp only [p, exchange, mem_union, Set.mem_sdiff, hs, hs', ht', ht'']

  · exact fun t => ⟨cut T t, τ '' cut T t, cut_subset T t,
      (image_mono (cut_subset T t)).trans hτ.mapsTo.image_subset, rfl⟩

end Wavelets.Exchange
