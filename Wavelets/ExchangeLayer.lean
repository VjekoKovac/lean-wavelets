module

public import Wavelets.ExchangeCore
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Analysis.SpecificLimits.Basic

/-!
## Selecting a layer

For every possible layer we use all points which admit a match there.
These domains can overlap across distinct layers. Within one layer the
matching is injective, so each layer still satisfies the geometric bound
of §5. This choice avoids imposing an order on the layers.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal symmDiff unitInterval Topology

namespace Wavelets.Exchange

variable {E T A B F : Set ℝ} {x : ℝ}

/-- If two finite counts agree, a point belonging only to the second set
must have a translate belonging only to the first set. -/
theorem exists_match (he : per (ind A) x = per (ind B) x)
    (hf : per (ind A) x ≠ ∞) (hb : x ∈ B) (ha : x ∉ A) :
    ∃ k : ℤ, x + (k : ℝ) ∈ A \ B := by
  by_contra! h
  have hh : per (ind A) x + 1 ≤ per (ind B) x := by
    unfold per
    rw [ENNReal.tsum_eq_add_tsum_ite (f := fun i : ℤ => ind A (x + (i : ℝ))) 0,
      ENNReal.tsum_eq_add_tsum_ite (f := fun i : ℤ => ind B (x + (i : ℝ))) 0,
      Int.cast_zero, add_zero, show ind A x = 0 from indicator_of_notMem ha _,
      show ind B x = 1 from indicator_of_mem hb _, zero_add, add_comm _ 1]
    refine add_le_add le_rfl (ENNReal.tsum_le_tsum fun i => ?_)
    by_cases hi : i = 0
    · simp [hi]
    rw [ite_eq_right hi, ite_eq_right hi]
    by_cases hai : x + (i : ℝ) ∈ A
    · have hbi : x + (i : ℝ) ∈ B := by_contra fun hn => h i ⟨hai, hn⟩
      simp [ind, hai, hbi]
    · simp [ind, hai]
  exact (ENNReal.lt_add_right hf one_ne_zero).not_ge (hh.trans_eq he.symm)

/-- The domain of the exchange with L = j + 1. -/
def layer (E F : Set ℝ) (j : ℕ) : Set ℝ :=
  (E ∩ core F) ∩ {x | per (ind E) x = 1} ∩
    ⋃ k : ℤ, (fun x => x + (k : ℝ)) ⁻¹' (shrink (j+1) E \ core F)

theorem measurable_layer (hE : MeasurableSet E) (hF : MeasurableSet F) (j : ℕ) :
    MeasurableSet (layer E F j) := by
  have hB := measurable_core hF
  exact ((hE.inter hB).inter (measurableSet_eq_fun (measurable_per hE) measurable_const)).inter
    (MeasurableSet.iUnion fun k =>
      ((measurable_shrink hE (j+1)).diff hB).preimage (measurable_id.add_const (k : ℝ)))

theorem layer_cover (hE : IsWaveletSet E) (hF : IsWaveletSet F)
    (he : dimension E =ᵐ[volume] dimension F) :
    E ∩ core F ≤ᵐ[volume] ⋃ j, layer E F j := by
  have hper := hE.core_dimension.symm.trans (he.trans hF.core_dimension)
  have hfin := per_finite (measurable_core hE.measurable) (hE.volume_core.trans_ne ENNReal.one_ne_top)
  filter_upwards [hper, hfin, hE.outside_core, hE.translates] with x hx hf hout ht h
  obtain ⟨k, hk, hk'⟩ := exists_match hx hf h.2 (hout h.1)
  obtain ⟨j, hj⟩ := mem_core_iff.mp hk
  exact mem_iUnion.mpr ⟨j, ⟨h, ht⟩, mem_iUnion.mpr ⟨k, hj, hk'⟩⟩

/-- The selected shift is measurable by countable search. Integer packing
makes the resulting map injective, even with spatially varying shifts. -/
theorem select_match (ht : MeasurableSet T) (ha : MeasurableSet A)
    (he : T ⊆ E) (hp : ∀ x ∈ T, per (ind E) x = 1)
    (hm : ∀ x ∈ T, ∃ k : ℤ, x + (k : ℝ) ∈ A) :
    ∃ τ : ℝ → ℝ, Measurable τ ∧ InjOn τ T ∧ MapsTo τ T A ∧
      ∀ x ∈ T, ∃ k : ℤ, τ x = x + (k : ℝ) := by
  classical
  obtain ⟨e, he'⟩ := exists_surjective_nat ℤ
  let P (x : ℝ) (n : ℕ) := x ∉ T ∨ x + (e n : ℝ) ∈ A
  have hex (x : ℝ) : ∃ n, P x n := by
    by_cases hx : x ∈ T
    · obtain ⟨k, hk⟩ := hm x hx
      obtain ⟨n, rfl⟩ := he' k
      exact ⟨n, Or.inr hk⟩
    · exact ⟨0, Or.inl hx⟩
  have hme (n : ℕ) : MeasurableSet {x | P x n} :=
    ht.compl.union (ha.preimage (measurable_id.add_const (e n : ℝ)))
  let k := fun x => e (Nat.find (hex x))
  let τ := fun x => x + (k x : ℝ)
  refine ⟨τ, measurable_id.add ((measurable_of_countable (fun n => (e n : ℝ))).comp
    (measurable_find hex hme)), ?_, ?_, fun x _ => ⟨k x, rfl⟩⟩
  · intro x hx y hy hxy
    have hu := (one_iff_unique (E := E) (fun n : ℤ => x + (n : ℝ))).mp (hp x hx)
    have heq : x + ((k x - k y : ℤ) : ℝ) = y := by
      change x + (k x : ℝ) = y + (k y : ℝ) at hxy
      rw [Int.cast_sub, ← add_sub_assoc, hxy, add_sub_cancel_right]
    have hz : k x - k y = 0 := hu.unique (heq.symm ▸ he hy : x + ((k x - k y : ℤ) : ℝ) ∈ E)
      (by simpa using he hx)
    simpa [hz] using heq
  · exact fun x hx => (Nat.find_spec (hex x)).resolve_left (not_not.mpr hx)

theorem layer_matching (hE : IsWaveletSet E) (hF : IsWaveletSet F) (j : ℕ) :
    ∃ τ : ℝ → ℝ, Measurable τ ∧ InjOn τ (layer E F j) ∧
      MapsTo τ (layer E F j) (shrink (j+1) E \ core F) ∧
      ∀ x ∈ layer E F j, ∃ k : ℤ, τ x = x + (k : ℝ) :=
  select_match (E := E) (measurable_layer hE.measurable hF.measurable j)
    ((measurable_shrink hE.measurable (j+1)).diff (measurable_core hF.measurable))
    (fun _ hx => hx.1.1.1) (fun _ hx => hx.1.2) (fun _ hx => mem_iUnion.mp hx.2)

theorem layer_bound (hE : IsWaveletSet E) (hF : IsWaveletSet F) (j : ℕ) :
    volume (layer E F j) ≤ (2⁻¹ : ℝ≥0∞) ^ (j+1) := by
  obtain ⟨τ, hτ, hi, hm, hs⟩ := layer_matching hE hF j
  have hT := measurable_layer hE.measurable hF.measurable j
  have hA := hT.image_of_measurable_injOn hτ hi
  have hmatch : Matched (layer E F j) (τ '' layer E F j) := ⟨τ, hi.bijOn_image, hs⟩
  rw [← hmatch.volume_eq hT hA]
  exact (measure_mono (hm.image_subset.trans sdiff_subset)).trans_eq (by
    rw [volume_shrink, hE.volume_eq_one, mul_one])

theorem layer_max (hE : IsWaveletSet E) (hF : IsWaveletSet F) :
    ∃ j, ∀ k, volume (layer E F k) ≤ volume (layer E F j) := by
  let f := fun j => volume (layer E F j)
  have hsum : ∑' j, f j ≤ 2 :=
    (ENNReal.tsum_le_tsum (layer_bound hE hF)).trans (by
      rw [ENNReal.tsum_geometric_add_one, ENNReal.one_sub_inv_two, inv_inv,
        ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]
      exact ENNReal.one_lt_two.le)
  by_cases hh : ∃ k, 0 < f k
  · obtain ⟨k, hk⟩ := hh
    have ht := ENNReal.tendsto_atTop_zero_of_tsum_ne_top
      (hsum.trans_lt (lt_top_iff_ne_top.mpr ENNReal.ofNat_ne_top)).ne
    obtain ⟨N, hN⟩ := eventually_atTop.1 (ht.eventually (eventually_lt_nhds hk))
    let S := insert k (Finset.range N)
    have hks : k ∈ S := Finset.mem_insert_self _ _
    obtain ⟨j, _, hj⟩ := Finset.exists_max_image S f ⟨k, hks⟩
    refine ⟨j, fun n => ?_⟩
    rcases lt_or_ge n N with hn|hn
    · exact hj n (Finset.mem_insert_of_mem (Finset.mem_range.mpr hn))
    · exact (hN n hn).le.trans (hj k hks)
  · push Not at hh
    exact ⟨0, fun k => (hh k).trans bot_le⟩

/-- One step chooses a largest admissible layer. The last inequality records
a lower bound on the increase in agreement for *every* available layer.
It also covers the case when every layer has zero measure. -/
theorem exchange_step (hE : IsWaveletSet E) (hF : IsWaveletSet F) :
    ∃ p : I → Set ℝ, p 0 = E ∧
      (∀ t, IsWaveletSet (p t) ∧ dimension (p t) =ᵐ[volume] dimension E) ∧
      (∀ t, Tendsto (fun s => volume (p s ∆ p t)) (𝓝 t) (𝓝 0)) ∧
      (∀ t, core E ∩ core F ⊆ core (p t) ∩ core F) ∧
      (∀ k, volume (core E ∩ core F) + volume (layer E F k) ≤
        volume (core (p 1) ∩ core F)) := by
  obtain ⟨j, hj⟩ := layer_max hE hF
  let T := layer E F j
  obtain ⟨τ, hτ, hi, hm, hs⟩ := layer_matching hE hF j
  let A := τ '' T
  have ht : T ⊆ E := fun _ hx => hx.1.1.1
  have hb : T ⊆ core F := fun _ hx => hx.1.1.2
  have ha : A ⊆ shrink (j+1) E \ core F := hm.image_subset
  have hdis : Disjoint A (core F) := disjoint_left.mpr fun _ hx => (ha hx).2
  have he : scale (j+1) A ⊆ E := image_subset_iff.mpr (ha.trans sdiff_subset)
  have hd : Disjoint T (scale (j+1) A) := by
    refine disjoint_left.mpr ?_
    rintro _ ht' ⟨a, ha', rfl⟩
    exact (ha ha').2 (core_down _ (hb ht'))
  have hmt := measurable_layer hE.measurable hF.measurable j
  obtain ⟨p, hp0, hp1, hp, hc, hpiece⟩ := exchange_path hE hmt ht he hd hτ hi.bijOn_image hs
  refine ⟨p, hp0, hp, hc, ?_, ?_⟩
  · intro t
    obtain ⟨U, V, hu, hv, heq⟩ := hpiece t
    rw [heq]
    exact subset_union_left.trans (exchange_gain (Nat.succ_pos j) (hu.trans hb)
      (hdis.mono_left hv))
  · intro k
    rw [hp1]
    have had : AEDisjoint volume (core E ∩ core F) T := by
      have hh : ∀ᵐ x ∂volume, x ∉ (core E ∩ core F) ∩ T :=
        hE.outside_core.mono fun _ hx hh => hx (ht hh.2) hh.1.1
      simpa only [AEDisjoint, ae_iff, not_not, ofPred_mem_eq] using hh
    exact (add_le_add le_rfl (hj k)).trans
      ((measure_union₀ hmt.nullMeasurableSet had).symm.le.trans
        (measure_mono (exchange_gain (Nat.succ_pos _) hb hdis)))

end Wavelets.Exchange
