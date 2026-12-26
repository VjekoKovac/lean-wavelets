module

public import Wavelets.FiniteSection
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.Logic.Equiv.Nat

/-!
# Absolute-sinc weights for the deformation

Section 4 of *Wavelets Connectivity Problem*. The factor two in the
two-scale relation and the different orders for positive and negative
frequencies are proved for the specific real symbol.
-/

@[expose] public section

noncomputable section
namespace Wavelets.Fiber

open Real

/-- The multiplier base, including its value at zero. -/
def symbol (ξ : ℝ) : ℝ := |sinc (ξ * π)|

def mask (ξ : ℝ) : ℝ := |cos (ξ * π)|

theorem symbol_continuous : Continuous symbol :=
  (continuous_sinc.comp (continuous_id.mul continuous_const)).abs

theorem symbol_range (ξ : ℝ) : 0 ≤ symbol ξ ∧ symbol ξ ≤ 1 :=
  ⟨abs_nonneg _, abs_sinc_le_one _⟩

@[simp] theorem symbol_zero : symbol 0 = 1 := by simp [symbol]

theorem symbol_scale (ξ : ℝ) : symbol (2 * ξ) = mask ξ * symbol ξ := by
  by_cases h : ξ = 0
  · simp [h,mask]
  have hπ := Real.pi_ne_zero
  have hn := mul_ne_zero h hπ
  unfold symbol mask
  rw [mul_assoc, sinc_of_ne_zero (mul_ne_zero (two_ne_zero) hn), sinc_of_ne_zero hn,
    Real.sin_two_mul, ← abs_mul]
  congr 1
  field_simp

theorem mask_periodic : Function.Periodic mask 1 := by
  intro x
  simp [mask, add_mul, cos_add_pi]

/-- Frequencies in the base interval with a strictly ordered family of weights. -/
def Regular (ξ : ℝ) : Prop := 0 < |ξ| ∧ |ξ| < 1 / 2

/-- For positive frequencies the standard zigzag is 0, −1, 1, −2, 2, ...
For negative frequencies negate every label in that list. -/
def ordering (ξ : ℝ) : ℕ ≃ ℤ :=
  if 0 < ξ then Equiv.intEquivNat.symm
  else Equiv.intEquivNat.symm.trans (Equiv.neg ℤ)

theorem zig_even (n : ℕ) : Equiv.intEquivNat.symm (2*n) = n :=
  Equiv.intEquivNat.symm_apply_eq.mpr rfl

theorem zig_odd (n : ℕ) : Equiv.intEquivNat.symm (2*n+1) = Int.negSucc n :=
  Equiv.intEquivNat.symm_apply_eq.mpr rfl

@[simp] theorem ordering_zero (ξ : ℝ) : ordering ξ 0 = 0 := by
  have h : Equiv.intEquivNat.symm 0 = 0 := Equiv.intEquivNat.symm_apply_eq.mpr rfl
  unfold ordering
  split <;> simp [h]

private theorem zigzag_increasing {ξ : ℝ} (h : 0 < ξ) (hu : ξ < 1 / 2) :
    StrictMono (fun n => |ξ + (Equiv.intEquivNat.symm n : ℝ)|) := by
  apply strictMono_nat_of_lt_succ
  intro n
  rcases Nat.even_or_odd n with ⟨m,rfl⟩ | ⟨m,rfl⟩
  · rw [← two_mul, zig_even, zig_odd, Int.cast_negSucc, Int.cast_natCast, Nat.cast_add,
      Nat.cast_one, abs_of_pos (by positivity), abs_of_neg (by linarith [(Nat.cast_nonneg (α := ℝ) m)])]
    linarith
  · rw [show 2*m+1+1 = 2*(m+1) by omega, zig_even, zig_odd, Int.cast_negSucc,
      Int.cast_natCast, Nat.cast_add, Nat.cast_one, abs_of_neg (by linarith [(Nat.cast_nonneg (α := ℝ) m)]),
      abs_of_pos (by positivity)]
    linarith

variable {ξ : ℝ}

theorem distance_order (h : Regular ξ) :
    StrictMono (fun n => |ξ + (ordering ξ n : ℝ)|) := by
  unfold ordering
  split
  next hp => exact zigzag_increasing hp ((le_abs_self ξ).trans_lt h.2)
  next hn =>
    have hn' := lt_of_le_of_ne (le_of_not_gt hn) (abs_pos.mp h.1)
    have hneg : -ξ < 1/2 := by simpa [abs_of_neg hn'] using h.2
    have hz := zigzag_increasing (neg_pos.mpr hn') hneg
    have he (n : ℕ) : |ξ + ((Equiv.intEquivNat.symm.trans (Equiv.neg ℤ)) n : ℝ)| =
        |-ξ + (Equiv.intEquivNat.symm n : ℝ)| := by
      change |ξ + ((-Equiv.intEquivNat.symm n : ℤ) : ℝ)| = _
      rw [Int.cast_neg, ← abs_neg (ξ + _), neg_add, neg_neg]
    simpa only [he] using hz

theorem translate_nonzero (h : Regular ξ) (k : ℤ) : ξ + k ≠ 0 := by
  obtain ⟨n,rfl⟩ := (ordering ξ).surjective k
  apply abs_pos.mp
  have he := (distance_order h).monotone (Nat.zero_le n)
  simp only [ordering_zero, Int.cast_zero, add_zero] at he
  exact h.1.trans_le he

theorem symbol_translate (h : Regular ξ) (k : ℤ) :
    symbol (ξ + k) = |sin (ξ * π)| / (π * |ξ + k|) := by
  rw [symbol, sinc_of_ne_zero (mul_ne_zero (translate_nonzero h k) pi_ne_zero),
    abs_div, abs_mul, abs_of_pos pi_pos, mul_comm |ξ + k|, add_mul,
    sin_add_int_mul_pi, abs_mul, abs_neg_one_zpow, one_mul]

theorem numerator_pos (h : Regular ξ) : 0 < |sin (ξ * π)| := by
  have ht : |ξ * π| < π := by
    rw [abs_mul, abs_of_pos pi_pos]
    exact mul_lt_of_lt_one_left pi_pos (h.2.trans (by norm_num))
  have hs := sinc_pos ht
  have hx := mul_ne_zero (abs_pos.mp h.1) pi_ne_zero
  rw [sinc_of_ne_zero hx] at hs
  apply abs_pos.mpr
  intro hz
  simp [hz] at hs

def sincWeights (h : Regular ξ) : Weights (ordering ξ) where
  a k := symbol (ξ + k)
  pos k := by
    rw [symbol_translate h]
    exact div_pos (numerator_pos h) (mul_pos pi_pos (abs_pos.mpr (translate_nonzero h k)))
  bound k := (symbol_range _).2
  anti := by
    intro m n hmn
    simp only [Function.comp_apply, symbol_translate h]
    exact div_lt_div_of_pos_left (numerator_pos h)
      (mul_pos pi_pos (abs_pos.mpr (translate_nonzero h _)))
      (mul_lt_mul_of_pos_left (distance_order h hmn) pi_pos)

end Wavelets.Fiber
