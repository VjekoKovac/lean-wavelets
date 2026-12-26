module

public import Wavelets.ExchangeLayer
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.Analysis.SpecificLimits.Basic

/-!
## Convergence of the exchanges

Step 2 of §5 of *Wavelets Connectivity Problem*. The gain pays for each
layer separately, so its mass tends to zero. The geometric bound permits
dominated convergence over the layers. We then exhaust the target core
by the positive dyadic dilates of the initial core.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal symmDiff unitInterval Topology

namespace Wavelets.Exchange

variable {E F : Set ℝ} {U : ℕ → Set ℝ}

/-- The elementary estimate from summing gains bounded by unit mass. -/
theorem gain_limit {a b : ℕ → ℝ≥0∞} (hb : ∀ n, b n ≤ 1)
    (h : ∀ n, b n + a n ≤ b (n+1)) : Tendsto a atTop (𝓝 0) := by
  have hs (m : ℕ) : ∑ i ∈ Finset.range m, a i ≤ b m := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ]
      exact (add_le_add ih le_rfl).trans (h m)
  have he : ∑' i, a i ≤ 1 := ENNReal.tsum_le_of_sum_range_le fun m => (hs m).trans (hb m)
  exact ENNReal.tendsto_atTop_zero_of_tsum_ne_top (he.trans_lt ENNReal.one_lt_top).ne

/-- The measure of the portion of the target core inside the current tile
tends to zero. Layer domains need only cover this portion up to null sets. -/
theorem boundary_limit (hF : IsWaveletSet F) (hu : ∀ n, IsWaveletSet (U n))
    (hd : ∀ n, dimension (U n) =ᵐ[volume] dimension F)
    (hg : ∀ n k, volume (core (U n) ∩ core F) + volume (layer (U n) F k) ≤
      volume (core (U (n+1)) ∩ core F)) :
    Tendsto (fun n => volume (U n ∩ core F)) atTop (𝓝 0) := by
  let a := fun n k => volume (layer (U n) F k)
  have ha (k : ℕ) : Tendsto (fun n => a n k) atTop (𝓝 0) :=
    gain_limit (b := fun n => volume (core (U n) ∩ core F))
      (fun _ => (measure_mono inter_subset_right).trans_eq hF.volume_core)
      (fun n => hg n k)
  let bound := fun k : ℕ => (2⁻¹ : ℝ≥0∞) ^ (k+1)
  have hfin : (∫⁻ k, bound k ∂Measure.count) ≠ ∞ := by
    rw [lintegral_count]
    unfold bound
    rw [ENNReal.tsum_geometric_add_one, ENNReal.one_sub_inv_two, inv_inv,
      ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]
    exact ENNReal.one_ne_top
  have ht := tendsto_lintegral_filter_of_dominated_convergence (μ := Measure.count)
    (F := a) (l := atTop) (f := fun _ => 0) bound
    (Eventually.of_forall fun _ => measurable_of_countable _)
    (Eventually.of_forall fun n => ae_of_all _ (layer_bound (hu n) hF))
    hfin (ae_of_all _ ha)
  simp only [lintegral_count, tsum_zero] at ht
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ => bot_le) fun n => (measure_mono_ae (layer_cover (hu n) hF (hd n))).trans
      (measure_iUnion_le _)

theorem scale_core_mono (E : Set ℝ) : Monotone fun m => scale m (core E) := by
  refine monotone_nat_of_le_succ fun m => ?_
  rintro _ ⟨y, hy, rfl⟩
  have hz : y ∈ scale 1 (core E) := by rw [double_core]; exact Or.inl hy
  obtain ⟨z, hz', rfl⟩ := hz
  exact ⟨z, hz', by simp only [pow_add, mul_assoc]⟩

theorem exhaust_limit (hE : IsWaveletSet E) (hF : IsWaveletSet F) :
    Tendsto (fun m => volume (core F \ scale m (core E))) atTop (𝓝 0) := by
  let S := fun m => core F \ scale m (core E)
  have hm (m : ℕ) : MeasurableSet (S m) :=
    (measurable_core hF.measurable).diff (measurable_scale m (measurable_core hE.measurable))
  have hs : Antitone S :=
    fun _ _ h => sdiff_subset_sdiff (Subset.refl _) (scale_core_mono E h)
  have hnull : volume (⋂ m, S m) = 0 := by
    have hh : ∀ᵐ x ∂volume, x ∉ ⋂ m, S m := by
      filter_upwards [hE.exhaust] with x hx h
      obtain ⟨m, hm⟩ := hx
      exact (mem_iInter.mp h m).2 hm
    simpa only [ae_iff, not_not, ofPred_mem_eq] using hh
  have hfin : volume (S 0) ≠ ∞ :=
    ((measure_mono sdiff_subset).trans_lt (hF.volume_core.trans_lt ENNReal.one_lt_top)).ne
  exact hnull ▸ tendsto_measure_iInter_atTop (fun m => (hm m).nullMeasurableSet) hs ⟨0,hfin⟩

/-- The error on the next dilate is contained in the current boundary
together with twice the error on the preceding dilate. -/
theorem error_subset (E F B : Set ℝ) :
    (core F \ core E) ∩ scale 1 B ⊆
      (E ∩ core F) ∪ scale 1 ((core F \ core E) ∩ B) := by
  rintro _ ⟨⟨hx, hx'⟩, y, hy, rfl⟩
  by_cases h : y ∈ core E
  · have hh : (2 : ℝ)^1*y ∈ scale 1 (core E) := ⟨y, h, rfl⟩
    rw [double_core] at hh
    exact Or.inl ⟨hh.resolve_left hx', hx⟩
  · exact Or.inr ⟨y, ⟨⟨core_down _ hx, h⟩, hy⟩, rfl⟩

theorem local_error_limit (hc : ∀ n, core E ∩ core F ⊆ core (U n) ∩ core F)
    (hr : Tendsto (fun n => volume (U n ∩ core F)) atTop (𝓝 0)) (m : ℕ) :
    Tendsto (fun n => volume ((core F \ core (U n)) ∩ scale m (core E))) atTop (𝓝 0) := by
  induction m with
  | zero =>
    have he (n : ℕ) : (core F \ core (U n)) ∩ scale 0 (core E) = ∅ := by
      rw [scale_zero]
      exact eq_empty_iff_forall_notMem.mpr fun _ h => h.1.2 (hc n ⟨h.2, h.1.1⟩).1
    simp only [he, measure_empty]
    exact tendsto_const_nhds
  | succ m ih =>
    have h2 := ENNReal.Tendsto.const_mul (a := 2) ih (Or.inr ENNReal.ofNat_ne_top)
    have hsum := hr.add h2
    rw [mul_zero, add_zero] at hsum
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
      (fun _ => bot_le) (fun n => ?_)
    rw [scale_succ m]
    exact ((measure_mono (error_subset _ _ _)).trans (measure_union_le _ _)).trans_eq (by
      rw [volume_scale, pow_one])

theorem global_error_limit (hE : IsWaveletSet E) (hF : IsWaveletSet F)
    (hc : ∀ n, core E ∩ core F ⊆ core (U n) ∩ core F)
    (hr : Tendsto (fun n => volume (U n ∩ core F)) atTop (𝓝 0)) :
    Tendsto (fun n => volume (core F \ core (U n))) atTop (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  have hhalf := ENNReal.half_pos hε.ne'
  obtain ⟨m, hm⟩ := (ENNReal.tendsto_nhds_zero.mp (exhaust_limit hE hF) _ hhalf).exists
  filter_upwards [ENNReal.tendsto_nhds_zero.mp (local_error_limit hc hr m) _ hhalf] with n hn
  have hsub : core F \ core (U n) ⊆
      (core F \ scale m (core E)) ∪ ((core F \ core (U n)) ∩ scale m (core E)) := by
    intro x hx
    by_cases h : x ∈ scale m (core E)
    · exact Or.inr ⟨hx, h⟩
    · exact Or.inl ⟨hx.1, h⟩
  exact (measure_mono hsub).trans ((measure_union_le _ _).trans
    ((add_le_add hm hn).trans_eq (ENNReal.add_halves ε)))

theorem equal_difference (he : MeasurableSet E) (hf : MeasurableSet F)
    (hu : volume E = 1) (hv : volume F = 1) :
    volume (E \ F) = volume (F \ E) := by
  have hfin : volume (E ∩ F) ≠ ∞ :=
    ((measure_mono inter_subset_left).trans_lt (hu.trans_lt ENNReal.one_lt_top)).ne
  apply (ENNReal.add_left_inj hfin).mp
  rw [measure_sdiff_add_inter _ hf, inter_comm E F, measure_sdiff_add_inter _ he, hu, hv]

private theorem diff_subset (hE : IsWaveletSet E) (hF : IsWaveletSet F) :
    E \ F ≤ᵐ[volume] scale 1 (core E \ core F) ∪ (core F \ core E) := by
  filter_upwards [hE.recover, hF.recover] with x hx hy h
  have h' : x ∈ scale 1 (core E) \ core E := hx ▸ h.1
  by_cases hb : x ∈ core F
  · exact Or.inr ⟨hb, h'.2⟩
  have hb' : x ∉ scale 1 (core F) := by
    intro hz
    exact h.2 (hy.symm ▸ (show x ∈ scale 1 (core F) \ core F from ⟨hz, hb⟩))
  obtain ⟨y, hy', rfl⟩ := h'.1
  exact Or.inl ⟨y, ⟨hy', fun h => hb' ⟨y, h, rfl⟩⟩, rfl⟩

/-- Symmetric difference of the tiles is at most three times that of the cores.
With both core masses equal to one, this is six times the one-sided error. -/
theorem wavelet_error_bound (hE : IsWaveletSet E) (hF : IsWaveletSet F) :
    volume (E ∆ F) ≤ 6 * volume (core F \ core E) := by
  have he := equal_difference hE.measurable hF.measurable hE.volume_eq_one hF.volume_eq_one
  have hc := equal_difference (measurable_core hE.measurable) (measurable_core hF.measurable)
    hE.volume_core hF.volume_core
  have hh := (measure_mono_ae (diff_subset hE hF)).trans (measure_union_le _ _)
  rw [volume_scale, pow_one, hc] at hh
  rw [measure_symmDiff_eq hE.measurable.nullMeasurableSet hF.measurable.nullMeasurableSet, ← he]
  exact (add_le_add hh hh).trans_eq (by
    simp only [← add_mul, ← add_one_mul]
    norm_num)

end Wavelets.Exchange
