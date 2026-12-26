module

public import Wavelets.ExchangeDefs

/-! # The Shannon wavelet set

The two half-open intervals are chosen so the translation tiling is exact and
the dilation tiling holds everywhere except at zero.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace Wavelets

open Exchange

def shannon : Set ℝ := Ico (-1) (-1/2) ∪ Ico (1/2) 1

/-- An orbit containing exactly one point of the set contributes one to its sum. -/
theorem sum_eq_one_of_unique_hit {E : Set ℝ} (p : ℤ → ℝ)
    (h : ∃! k, p k ∈ E) : ∑' i, ind E (p i) = 1 := by
  obtain ⟨k, hk, hu⟩ := h
  rw [tsum_eq_single k]
  · simp [ind, hk]
  · exact fun i hi => indicator_of_notMem (fun h => hi (hu i h)) _

theorem shannon_translation (x : ℝ) : ∃! k : ℤ, x + (k : ℝ) ∈ shannon := by
  have hb : ∃! k : ℤ, 0 ≤ x + (k : ℝ) ∧ x + (k : ℝ) < 1 := by
    simpa [mem_Ico, zsmul_eq_mul] using existsUnique_add_zsmul_mem_Ico (zero_lt_one : (0:ℝ) < 1) x 0
  obtain ⟨n, ⟨hl, hr⟩, hu⟩ := hb
  simp only [shannon, mem_union, mem_Ico]
  by_cases h : x + (n : ℝ) < 1/2
  · refine ⟨n - 1, Or.inl ?_, ?_⟩
    · push_cast
      constructor <;> linarith
    · rintro k (⟨h₁, h₂⟩ | ⟨h₁, h₂⟩)
      · have hk := hu (k+1) (by push_cast; constructor <;> linarith)
        omega
      · have hk := hu k (by constructor <;> linarith)
        subst k
        linarith
  · refine ⟨n, Or.inr ⟨not_lt.mp h, hr⟩, ?_⟩
    rintro k (⟨h₁, h₂⟩ | ⟨h₁, h₂⟩)
    · have hk := hu (k+1) (by push_cast; constructor <;> linarith)
      subst n
      push_cast at h
      linarith
    · exact hu k (by constructor <;> linarith)

theorem shannon_dilation {x : ℝ} (hx : x ≠ 0) : ∃! k : ℤ, (2 : ℝ) ^ k * x ∈ shannon := by
  have h2 : (1:ℝ) ≤ 2 := by norm_num
  have hpos (k : ℤ) : (0:ℝ) < 2 ^ (k + 1) := by positivity
  have aux (k : ℤ) :
      (2 : ℝ) ^ (-(k + 1)) * x ∈ shannon ↔
      -x ∈ Ioc ((2 : ℝ) ^ k) (2 ^ (k + 1)) ∨ x ∈ Ico ((2 : ℝ) ^ k) (2 ^ (k + 1)) := by
    simp only [shannon, mem_union, mem_Ico, mem_Ioc, zpow_neg,
      le_inv_mul_iff₀ (hpos k), inv_mul_lt_iff₀ (hpos k)]
    simp only [zpow_add_one₀ (by norm_num : (2:ℝ) ≠ 0)]
    constructor <;> rintro (⟨h₁, h₂⟩ | ⟨h₁, h₂⟩)
    · left; constructor <;> linarith
    · right; constructor <;> linarith
    · left; constructor <;> linarith
    · right; constructor <;> linarith
  apply ((Equiv.addRight (1:ℤ)).trans (Equiv.neg ℤ)).bijective.existsUnique_iff.mpr
  refine (existsUnique_congr aux).mpr ?_
  rcases lt_or_gt_of_ne hx with hneg | hp
  · obtain ⟨n, hn⟩ := exists_mem_Ioc_zpow (neg_pos.mpr hneg) (by norm_num : (1:ℝ) < 2)
    refine ⟨n, Or.inl hn, ?_⟩
    rintro k (hk | hk)
    · apply le_antisymm
      · by_contra! h
        exact hk.1.not_ge (hn.2.trans (zpow_le_zpow_right₀ h2 (by omega)))
      · by_contra! h
        exact hn.1.not_ge (hk.2.trans (zpow_le_zpow_right₀ h2 (by omega)))
    · exact (hneg.not_ge (le_trans (by positivity) hk.1)).elim
  · obtain ⟨n, hn⟩ := exists_mem_Ico_zpow hp (by norm_num : (1:ℝ) < 2)
    refine ⟨n, Or.inr hn, ?_⟩
    rintro k (hk | hk)
    · exact ((neg_neg_of_pos hp).not_ge (le_trans (by positivity) hk.1.le)).elim
    · apply le_antisymm
      · by_contra! h
        exact hn.2.not_ge ((zpow_le_zpow_right₀ h2 (by omega)).trans hk.1)
      · by_contra! h
        exact hk.2.not_ge ((zpow_le_zpow_right₀ h2 (by omega)).trans hn.1)

theorem shannon_isWaveletSet : IsWaveletSet shannon where
  measurable := measurableSet_Ico.union measurableSet_Ico
  translates := ae_of_all _ fun x =>
    sum_eq_one_of_unique_hit (fun k : ℤ => x + (k : ℝ)) (shannon_translation x)
  dilates := by
    have h : ∀ᵐ x : ℝ ∂volume, x ≠ 0 := by simp [ae_iff]
    filter_upwards [h] with x hx
    exact sum_eq_one_of_unique_hit (fun k : ℤ => (2 : ℝ) ^ k * x) (shannon_dilation hx)

theorem exists_waveletSet : ∃ E, IsWaveletSet E := ⟨shannon, shannon_isWaveletSet⟩

end Wavelets
