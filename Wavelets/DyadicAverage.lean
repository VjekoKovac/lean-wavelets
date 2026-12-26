module

public import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.Ring.Periodic

/-!
## Averaging the residue classes of powers of two

For each octave the integer frequencies split into arithmetic progressions.
The mean over a full period recovers the total mass divided by the period.
A summable majorant permits exchanging the limit and the octave sum.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace Wavelets.DyadicAverage

def mean (N : ℕ) (u : ℤ → ℝ≥0∞) :=
  ((2 : ℝ≥0∞) ^ N)⁻¹ * ∑ l ∈ Finset.range (2 ^ N), u (l : ℤ)

theorem mean_const (N : ℕ) (x : ℝ≥0∞) : mean N (fun _ => x) = x := by
  rw [mean, Finset.sum_const, nsmul_eq_mul, Finset.card_range, Nat.cast_pow, Nat.cast_ofNat,
    ENNReal.inv_mul_cancel_left (pow_ne_zero _ two_ne_zero) (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)]

theorem mean_le (N : ℕ) {u : ℤ → ℝ≥0∞} {c : ℝ≥0∞} (h : ∀ l, u l ≤ c) :
    mean N u ≤ c :=
  by
    refine le_trans ?_ (mean_const N c).le
    unfold mean
    exact mul_le_mul_right (Finset.sum_le_sum (fun (i : ℕ) _ => h (i : ℤ))) _

theorem mean_tsum (N : ℕ) (u : ℕ → ℤ → ℝ≥0∞) :
    mean N (fun l => ∑' j, u j l) = ∑' j, mean N (u j) := by
  have he (v : ℤ → ℝ≥0∞) :
      mean N v = ((2 : ℝ≥0∞) ^ N)⁻¹ * ∑' l : Fin (2 ^ N), v (l.val : ℤ) := by
    rw [mean, tsum_fintype, Fin.sum_univ_eq_sum_range (fun l => v (l : ℤ))]
  simp_rw [he]
  rw [ENNReal.tsum_comm, ENNReal.tsum_mul_left]

/-- Every integer has a unique representation r - K m with 0 ≤ r < K. -/
theorem residue_bijective (K : ℕ) (hK : 0 < K) :
    Function.Bijective (fun p : Fin K × ℤ => (p.1.val : ℤ) - K * p.2) := by
  have hk : (0 : ℤ) < K := Int.ofNat_lt.mpr hK
  constructor
  · rintro ⟨i,m⟩ ⟨j,n⟩ h
    change (i.val : ℤ) - K * m = (j.val : ℤ) - K * n at h
    have hh := congrArg (· % (K : ℤ)) h
    rw [Int.sub_mul_emod_self_left, Int.sub_mul_emod_self_left,
      Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr i.isLt),
      Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr j.isLt)] at hh
    have he : i = j := Fin.ext (Int.natCast_inj.mp hh)
    subst j
    exact Prod.ext rfl (mul_left_cancel₀ hk.ne' (sub_right_inj.mp h))
  · intro z
    have hn := Int.emod_nonneg z hk.ne'
    have hlt : (z % K).toNat < K := (Int.toNat_lt hn).mpr (Int.emod_lt_of_pos _ hk)
    refine ⟨(⟨_, hlt⟩, -(z / K)), ?_⟩
    change (((z % K).toNat : ℤ) - K * -(z / K)) = z
    rw [Int.toNat_of_nonneg hn, mul_neg, sub_neg_eq_add, Int.emod_add_mul_ediv]

def residue (J : ℕ) (a : ℤ → ℝ≥0∞) (l : ℤ) :=
  ∑' m : ℤ, a (l - 2^J * m)

theorem residue_le (J : ℕ) (a : ℤ → ℝ≥0∞) (l : ℤ) :
    residue J a l ≤ ∑' m : ℤ, a m := by
  refine ENNReal.tsum_comp_le_tsum_of_injective (f := fun m => l - 2^J * m) ?_ a
  intro i j h
  exact mul_left_cancel₀ (pow_ne_zero _ (two_ne_zero : (2:ℤ) ≠ 0)) (sub_right_inj.mp h)

theorem mean_residue (J : ℕ) (a : ℤ → ℝ≥0∞) :
    mean J (residue J a) = ((2 : ℝ≥0∞)^J)⁻¹ * ∑' m : ℤ, a m := by
  let e := Equiv.ofBijective _ (residue_bijective (2^J) (pow_pos zero_lt_two _))
  have h := e.tsum_eq a
  change (∑' p : Fin (2^J) × ℤ, a (p.1.val - ((2^J : ℕ) : ℤ) * p.2)) = ∑' m, a m at h
  rw [ENNReal.tsum_prod', tsum_fintype] at h
  simp only [Nat.cast_pow, Nat.cast_ofNat] at h
  rw [mean, ← h, ← Fin.sum_univ_eq_sum_range (fun l : ℕ => residue J a (l : ℤ))]
  rfl

theorem residue_periodic (J : ℕ) (a : ℤ → ℝ≥0∞) :
    Function.Periodic (residue J a) (2^J) := by
  intro l
  unfold residue
  rw [← (Equiv.addRight (1 : ℤ)).tsum_eq]
  refine tsum_congr fun m => ?_
  change a (l + 2 ^ J - 2 ^ J * (m + 1)) = _
  rw [mul_add, mul_one, add_sub_add_right_eq_sub]

theorem mean_succ {N : ℕ} {u : ℤ → ℝ≥0∞} (h : Function.Periodic u (2^N)) :
    mean (N+1) u = mean N u := by
  have hp (l : ℕ) : u (((2^N + l : ℕ) : ℤ)) = u (l : ℤ) := by
    rw [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, add_comm, h]
  rw [mean, mean, pow_succ' (2 : ℕ), two_mul, Finset.sum_range_add]
  simp_rw [hp]
  rw [pow_succ' (2 : ℝ≥0∞), ← two_mul, ENNReal.mul_inv
    (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top),
    mul_comm (2⁻¹ : ℝ≥0∞), mul_assoc,
    ENNReal.inv_mul_cancel_left two_ne_zero ENNReal.ofNat_ne_top]

theorem mean_periodic {J N : ℕ} {u : ℤ → ℝ≥0∞} (h : Function.Periodic u (2^J)) (hn : J ≤ N) :
    mean N u = mean J u := by
  induction N, hn using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    refine (mean_succ ?_).trans ih
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [pow_add, mul_comm]
    simpa using h.nat_mul (2^k)

/-- If the sum over octaves is independent of the shift, each residue-class
sum may be replaced by its mean. -/
theorem invariant_sum (a : ℕ → ℤ → ℝ≥0∞) (c : ℝ≥0∞)
    (hf : ∑' j, ∑' m : ℤ, a j m ≠ ∞)
    (h : ∀ l, ∑' j, residue (j+1) (a j) l = c) :
    c = ∑' j : ℕ, ((2 : ℝ≥0∞) ^ (j+1))⁻¹ * ∑' m : ℤ, a j m := by
  let v := fun j => residue (j+1) (a j)
  let F := fun N j => mean N (v j)
  let f := fun j => mean (j+1) (v j)
  have hc (N : ℕ) : ∑' j, F N j = c := by
    change ∑' j, mean N (v j) = c
    rw [← mean_tsum]
    simp_rw [show ∀ l, ∑' j, v j l = c from h, mean_const]
  have hlim (j : ℕ) : Tendsto (fun N => F N j) atTop (𝓝 (f j)) :=
    tendsto_const_nhds.congr' ((eventually_ge_atTop (j+1)).mono
      fun _ hn => (mean_periodic (residue_periodic _ _) hn).symm)
  have hb (N j : ℕ) : F N j ≤ ∑' m, a j m := mean_le N (residue_le _ _)
  have ht := tendsto_lintegral_filter_of_dominated_convergence (μ := Measure.count)
    (F := F) (l := atTop) (f := f) (fun j => ∑' m, a j m)
    (Eventually.of_forall fun _ => measurable_of_countable _)
    (Eventually.of_forall fun N => ae_of_all _ (hb N))
    (by rw [lintegral_count]; exact hf) (ae_of_all _ hlim)
  simp only [lintegral_count, hc] at ht
  have he : c = ∑' j, f j := tendsto_nhds_unique tendsto_const_nhds ht
  exact he.trans (tsum_congr fun _ => mean_residue _ _)

end Wavelets.DyadicAverage
