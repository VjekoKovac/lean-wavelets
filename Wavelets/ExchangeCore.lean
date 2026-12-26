module

public import Wavelets.ExchangePath
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
## Generalized scaling sets

This file verifies the identities for the generalized scaling set from §5
of *Wavelets Connectivity Problem*, including the agreement gained by an exchange.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal symmDiff unitInterval Topology Pointwise

namespace Wavelets.Exchange

variable {E T A B F : Set ℝ} {L : ℕ}

/-- The simultaneous tilings can also be used in the unique-representative form. -/
theorem one_iff_unique {ι : Type*} (p : ι → ℝ) :
    (∑' i, ind E (p i)) = 1 ↔ ∃! i, p i ∈ E := by
  classical
  constructor
  · intro h
    obtain ⟨i, hi⟩ : ∃ i, p i ∈ E := by
      by_contra! hne
      simp [ind, hne] at h
    refine ⟨i, hi, fun j hj => ?_⟩
    by_contra hji
    rw [ENNReal.tsum_eq_add_tsum_ite i, show ind E (p i) = 1 from indicator_of_mem hi _] at h
    have hz := (ENNReal.add_right_inj ENNReal.one_ne_top).mp (h.trans (add_zero 1).symm)
    have h0 := ENNReal.tsum_eq_zero.mp hz j
    simp [ind, hji, hj] at h0
  · rintro ⟨i, hi, hu⟩
    rw [tsum_eq_single (f := fun i => ind E (p i)) i (fun j hj => indicator_of_notMem (fun h => hj (hu j h)) _)]
    exact indicator_of_mem hi _

theorem IsWaveletSet.unique_translation (h : IsWaveletSet E) :
    ∀ᵐ x ∂volume, ∃! k : ℤ, x + (k : ℝ) ∈ E :=
  h.translates.mono fun x hx => (one_iff_unique (fun k : ℤ => x + (k : ℝ))).mp hx

theorem IsWaveletSet.unique_dilation (h : IsWaveletSet E) :
    ∀ᵐ x ∂volume, ∃! j : ℤ, (2 : ℝ) ^ j * x ∈ E :=
  h.dilates.mono fun x hx => (one_iff_unique (fun j : ℤ => (2 : ℝ) ^ j * x)).mp hx

theorem per_periodic (f : ℝ → ℝ≥0∞) (x : ℝ) (k : ℤ) :
    per f (x + (k : ℝ)) = per f x := by
  unfold per
  rw [← (Equiv.addLeft k).tsum_eq (fun j : ℤ => f (x + (j : ℝ)))]
  exact tsum_congr fun j => by
    change f (x + k + j) = f (x + ((k+j : ℤ) : ℝ))
    rw [Int.cast_add, add_assoc]

theorem measurable_per (hE : MeasurableSet E) : Measurable (per (ind E)) :=
  Measurable.tsum fun k => (measurable_const.indicator hE).comp
    (measurable_id.add_const (k : ℝ))

theorem per_finite (hE : MeasurableSet E) (hf : volume E ≠ ∞) :
    ∀ᵐ x ∂volume, per (ind E) x ≠ ∞ := by
  have h := (ae_restrict_iff' measurableSet_Ico).mp
    (ae_lt_top (measurable_per hE) ((integral_per hE).trans_ne hf))
  have hall : ∀ᵐ x ∂volume, ∀ k : ℤ, x + (k : ℝ) ∈ Ico (0 : ℝ) 1 →
      per (ind E) (x + (k : ℝ)) < ∞ :=
    ae_all_iff.mpr fun k => (measurePreserving_add_right volume (k : ℝ)).quasiMeasurePreserving.ae h
  filter_upwards [hall] with x hx
  have h' := hx (-⌊x⌋) (by
    rw [Int.cast_neg, ← sub_eq_add_neg]
    exact ⟨Int.fract_nonneg x, Int.fract_lt_one x⟩)
  rw [per_periodic] at h'
  exact h'.ne

/-- An individual negative dyadic dilate. -/
def shrink (j : ℕ) (E : Set ℝ) := (fun x => (2 : ℝ) ^ j * x) ⁻¹' E

theorem measurable_shrink (hE : MeasurableSet E) (j : ℕ) : MeasurableSet (shrink j E) :=
  hE.preimage (measurable_const.mul measurable_id)

theorem volume_shrink (j : ℕ) (E : Set ℝ) :
    volume (shrink j E) = (2⁻¹ : ℝ≥0∞)^j * volume E := by
  have hp : (0 : ℝ) < 2 ^ j := pow_pos zero_lt_two _
  have hh := Measure.addHaar_preimage_smul volume hp.ne' E
  rw [Module.finrank_self, pow_one, abs_of_pos (inv_pos.mpr hp),
    ENNReal.ofReal_inv_of_pos hp, ENNReal.ofReal_pow zero_lt_two.le,
    ENNReal.ofReal_ofNat, ENNReal.inv_pow] at hh
  exact hh

theorem volume_scale (j : ℕ) (E : Set ℝ) :
    volume (scale j E) = (2 : ℝ≥0∞)^j * volume E := by
  have hp : (0 : ℝ) < 2 ^ j := pow_pos zero_lt_two _
  have hh := Measure.addHaar_smul_of_nonneg volume hp.le E
  rw [Module.finrank_self, pow_one, ENNReal.ofReal_pow zero_lt_two.le,
    ENNReal.ofReal_ofNat] at hh
  exact hh

/-- Generalized scaling set (the union over strictly negative scales). -/
def core (E : Set ℝ) : Set ℝ := {x | ∃ j : ℕ, 0 < j ∧ (2 : ℝ)^j*x ∈ E}

theorem mem_core_iff {x : ℝ} :
    x ∈ core E ↔ ∃ j : ℕ, (2 : ℝ) ^ (j + 1) * x ∈ E := by
  constructor
  · rintro ⟨_|j, hj, hx⟩
    · exact (Nat.not_lt_zero _ hj).elim
    · exact ⟨j, hx⟩
  · rintro ⟨j, hx⟩
    exact ⟨j + 1, Nat.succ_pos _, hx⟩

theorem core_eq (E : Set ℝ) : core E = ⋃ j : ℕ, shrink (j + 1) E := by
  ext x
  rw [mem_core_iff, mem_iUnion]
  rfl

theorem measurable_core (hE : MeasurableSet E) : MeasurableSet (core E) := by
  rw [core_eq]
  exact MeasurableSet.iUnion fun _ => measurable_shrink hE _

theorem IsWaveletSet.ind_core (hE : IsWaveletSet E) :
    ind (core E) =ᵐ[volume] fun x => ∑' j : ℕ, ind E ((2 : ℝ) ^ (j + 1) * x) := by
  filter_upwards [hE.unique_dilation] with x hx
  by_cases hc : x ∈ core E
  · obtain ⟨j, hj⟩ := mem_core_iff.mp hc
    rw [show ind (core E) x = 1 from indicator_of_mem hc _]
    symm
    apply (one_iff_unique _).mpr
    refine ⟨j, hj, fun k hk => ?_⟩
    have he := hx.unique (y₁ := ((k + 1 : ℕ) : ℤ)) (y₂ := ((j + 1 : ℕ) : ℤ))
      (by rw [zpow_natCast]; exact hk) (by rw [zpow_natCast]; exact hj)
    exact Nat.succ.inj (Int.ofNat_injective he)
  · rw [show ind (core E) x = 0 from indicator_of_notMem hc _]
    exact (ENNReal.tsum_eq_zero.mpr fun j =>
      indicator_of_notMem (fun hj => hc (mem_core_iff.mpr ⟨j, hj⟩)) _).symm

theorem IsWaveletSet.core_dimension (hE : IsWaveletSet E) :
    dimension E =ᵐ[volume] per (ind (core E)) := by
  filter_upwards [per_congr hE.ind_core] with x hx
  rw [hx]
  exact ENNReal.tsum_comm

theorem IsWaveletSet.volume_core (hE : IsWaveletSet E) : volume (core E) = 1 := by
  have hind (j : ℕ) (x : ℝ) :
      ind E ((2 : ℝ) ^ (j+1) * x) = ind (shrink (j + 1) E) x := by
    by_cases h : (2 : ℝ) ^ (j+1) * x ∈ E <;> simp [ind, shrink, h]
  rw [← lintegral_indicator_one (measurable_core hE.measurable)]
  change (∫⁻ x, ind (core E) x) = 1
  rw [lintegral_congr_ae hE.ind_core]
  simp_rw [hind]
  rw [lintegral_tsum (f := fun j => ind (shrink (j+1) E)) (fun j => (measurable_const.indicator
    (measurable_shrink hE.measurable (j+1))).aemeasurable)]
  have he (j : ℕ) : (∫⁻ x, ind (shrink (j + 1) E) x) = (2⁻¹ : ℝ≥0∞) ^ (j+1) := by
    exact (lintegral_indicator_one (measurable_shrink hE.measurable _)).trans (by
      rw [volume_shrink, hE.volume_eq_one, mul_one])
  simp_rw [he]
  rw [ENNReal.tsum_geometric_add_one, ENNReal.one_sub_inv_two, inv_inv,
    ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]

theorem core_down {x : ℝ} (n : ℕ) (h : (2 : ℝ)^n * x ∈ core E) : x ∈ core E := by
  obtain ⟨j, hj, hjx⟩ := h
  exact ⟨j+n, Nat.add_pos_left hj _, by rw [pow_add, mul_assoc]; exact hjx⟩

theorem double_core (E : Set ℝ) : scale 1 (core E) = core E ∪ E := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨n, hn⟩ := mem_core_iff.mp hy
    cases n with
    | zero => exact Or.inr hn
    | succ n =>
      exact Or.inl ⟨n+1, Nat.succ_pos _, by rw [← mul_assoc, ← pow_add]; exact hn⟩
  · intro hx
    refine ⟨x / (2:ℝ)^1, ?_, mul_div_cancel₀ _ (pow_ne_zero _ two_ne_zero)⟩
    rcases hx with ⟨j, _, hj⟩|hx
    · exact ⟨j+1, Nat.succ_pos _, by
        rw [pow_add, mul_assoc, mul_div_cancel₀ _ (pow_ne_zero _ two_ne_zero)]; exact hj⟩
    · exact ⟨1, Nat.succ_pos _, by rw [mul_div_cancel₀ _ (pow_ne_zero _ two_ne_zero)]; exact hx⟩

theorem IsWaveletSet.outside_core (hE : IsWaveletSet E) :
    ∀ᵐ x ∂volume, x ∈ E → x ∉ core E := by
  filter_upwards [hE.unique_dilation] with x hx hxe hxc
  obtain ⟨j, hj, he⟩ := hxc
  have heq : (j : ℤ) = 0 := hx.unique (by rw [zpow_natCast]; exact he) (by simpa using hxe)
  omega

theorem IsWaveletSet.recover (hE : IsWaveletSet E) :
    E =ᵐ[volume] scale 1 (core E) \ core E := by
  rw [double_core]
  filter_upwards [hE.outside_core] with x hx
  exact propext ⟨fun h => ⟨Or.inr h, hx h⟩, fun h => h.1.resolve_left h.2⟩

/-- Almost every halving orbit eventually belongs to the generalized scaling set. -/
theorem IsWaveletSet.exhaust (hE : IsWaveletSet E) :
    ∀ᵐ x ∂volume, ∃ n : ℕ, x ∈ scale n (core E) := by
  filter_upwards [hE.unique_dilation] with x hx
  obtain ⟨j, hj, _⟩ := hx
  let n := (-j).toNat + 1
  let m := j.toNat + 1
  have he : (m : ℤ) - n = j := by unfold m n; omega
  refine ⟨n, x / (2:ℝ)^n, ⟨m, Nat.succ_pos _, ?_⟩, mul_div_cancel₀ _ (pow_ne_zero _ two_ne_zero)⟩
  rw [← he, zpow_sub₀ (two_ne_zero : (2:ℝ) ≠ 0), zpow_natCast, zpow_natCast, div_mul_eq_mul_div]
    at hj
  rw [← mul_div_assoc]
  exact hj

/-- The agreement with the target never shrinks and includes the switched portion. -/
theorem exchange_gain (hL : 0 < L) (ht : T ⊆ core F) (ha : Disjoint A (core F)) :
    (core E ∩ core F) ∪ T ⊆ core (exchange E T A L) ∩ core F := by
  rintro x (⟨⟨j, hj, hjx⟩, hF⟩|hx)
  · refine ⟨?_, hF⟩
    by_cases hm : (2 : ℝ)^j*x ∈ T ∪ scale L A
    · rcases hm with hm|⟨a, ha', he⟩
      · exact ⟨L+j, Nat.add_pos_left hL _, Or.inr (Or.inr
          ⟨(2:ℝ)^j*x, hm, by rw [pow_add, mul_assoc]⟩)⟩
      · change (2:ℝ)^L*a = 2^j*x at he
        rcases le_or_gt j L with hle|hgt
        · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
          rw [pow_add, mul_assoc] at he
          have hk := mul_left_cancel₀ (pow_ne_zero _ (two_ne_zero : (2:ℝ) ≠ 0)) he
          exact (disjoint_left.mp ha ha' (core_down k (hk.symm ▸ hF))).elim
        · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hgt.le
          rw [pow_add, mul_assoc] at he
          have hk := mul_left_cancel₀ (pow_ne_zero _ (two_ne_zero : (2:ℝ) ≠ 0)) he
          exact ⟨k, by omega, Or.inr (Or.inl (hk ▸ ha'))⟩
    · exact ⟨j, hj, Or.inl ⟨hjx, hm⟩⟩
  · exact ⟨⟨L, hL, Or.inr (Or.inr ⟨x, hx, rfl⟩)⟩, ht hx⟩

end Wavelets.Exchange
