module

public import Wavelets.RangeDefs
public import Wavelets.ExchangeCore
import Wavelets.DyadicAverage

/-!
## Recovering the diagonal by averaging integer modulations

On a translated cell, the inner products at a fixed negative scale are
Fourier coefficients in one residue class. Parseval on a length-one
interval gives their total over all classes. Disjoint dilates of the
test support provide an integrable bound over all scales.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal InnerProductSpace ComplexConjugate Pointwise

namespace Wavelets.Exchange

open DyadicAverage

variable {S : Set ℝ} {a : ℝ} {f g : H}

private theorem character_scaled (m : ℤ) (j : ℕ) (x : ℝ) :
    character m ((2 : ℝ)^j*x) = character (2^j*m) x := by
  rw [character, character, fourier_coe_apply, fourier_coe_apply]
  push_cast
  ring_nf

private theorem characters_mul (l n : ℤ) (x : ℝ) :
    character l x * conj (character n x) = character (l-n) x := by
  unfold character
  rw [← fourier_neg, ← fourier_add, neg_sub, neg_neg, sub_eq_neg_add]

/-- At octave J = j + 1 the modulation index m is multiplied by 2^J. -/
theorem low_character (f : H) (j : ℕ) (m : ℤ) :
    ⇑(low f j m) =ᵐ[volume] fun x => character (2^(j+1)*m) x * D (negative j) f x := by
  have he : ⇑(D (negative j) f) =ᵐ[volume] fun x =>
      Real.sqrt ((2:ℝ)^(j+1)) • f ((2:ℝ)^(j+1)*x) := by
    simpa only [negative, neg_neg, ← Int.natCast_succ, zpow_natCast] using D_apply (negative j) f
  filter_upwards [low_apply f j m, he, (qmp (pow_ne_zero (j+1) two_ne_zero)).ae
    (modulate_apply m f)] with x hx hy hz
  rw [hx, hy, hz, character_scaled, mul_smul_comm]

private def sample (S : Set ℝ) (g v : H) : ℝ → ℂ :=
  S.indicator (fun x => g x * conj (v x))

private theorem sample_norm (v : H)
    (hg : ∀ᵐ x ∂volume, ‖g x‖ = S.indicator (fun _ => (1:ℝ)) x) :
    ∀ᵐ x ∂volume, ‖sample S g v x‖ = S.indicator (fun y => ‖v y‖) x := by
  filter_upwards [hg] with x hx
  by_cases hs : x ∈ S <;> simp [sample, hx, hs]

private theorem sample_mem (hS : MeasurableSet S) (v : H)
    (hg : ∀ᵐ x ∂volume, ‖g x‖ = S.indicator (fun _ => (1:ℝ)) x) :
    MemLp (sample S g v) 2 volume := by
  have hm : Measurable (sample S g v) := ((Lp.stronglyMeasurable g).measurable.mul
    (continuous_star.measurable.comp (Lp.stronglyMeasurable v).measurable)).indicator hS
  refine (Lp.memLp v).of_le hm.aestronglyMeasurable ?_
  filter_upwards [sample_norm v hg] with x hx
  rw [hx]
  by_cases h : x ∈ S <;> simp [h]

private theorem inner_sample (hs : S ⊆ Ico a (a+1))
    (hg : ∀ᵐ x ∂volume, ‖g x‖ = S.indicator (fun _ => (1:ℝ)) x)
    (f : H) (j : ℕ) (l m : ℤ) :
    ⟪low f j m, modulate l g⟫_ℂ =
      fourierCoeffOn (lt_add_of_pos_right a zero_lt_one) (sample S g (D (negative j) f))
        (l - 2^(j+1) * m) := by
  rw [fourierCoeffOn_eq_integral, add_sub_cancel_left, one_div, inv_one, one_smul,
    intervalIntegral.integral_of_le (le_add_of_nonneg_right zero_le_one),
    ← integral_Ico_eq_integral_Ioc, ← integral_indicator measurableSet_Ico, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [low_character f j m, modulate_apply l g, hg] with x hx hy hz
  by_cases h : x ∈ S
  · rw [indicator_of_mem (hs h), sample, indicator_of_mem h, hx, hy,
      RCLike.inner_apply, map_mul, smul_eq_mul]
    rw [← character, ← characters_mul]
    ring
  · rw [indicator_of_notMem h, norm_eq_zero] at hz
    rw [hy, hz, mul_zero, inner_zero_right]
    by_cases h' : x ∈ Ico a (a+1) <;> simp [sample, h, h']

private theorem sample_parseval (hS : MeasurableSet S) (hs : S ⊆ Ico a (a+1))
    (hg : ∀ᵐ x ∂volume, ‖g x‖ = S.indicator (fun _ => (1:ℝ)) x) (v : H) :
    ∑' n : ℤ, ‖fourierCoeffOn (lt_add_of_pos_right a zero_lt_one) (sample S g v) n‖ₑ ^ 2 =
      ∫⁻ x in S, ‖v x‖ₑ ^ 2 := by
  have hm := sample_mem hS v hg
  have hp := hasSum_sq_fourierCoeffOn (lt_add_of_pos_right a zero_lt_one) (hm.restrict _)
  have he : (∫ x in Ico a (a+1), ‖sample S g v x‖ ^ 2) = ∫ x in S, ‖v x‖ ^ 2 := by
    rw [← integral_indicator measurableSet_Ico, ← integral_indicator hS]
    apply integral_congr_ae
    filter_upwards [sample_norm v hg] with x hx
    by_cases h : x ∈ S
    · simp [hx, h, hs h]
    · by_cases h' : x ∈ Ico a (a+1) <;> simp [hx, h, h']
  rw [add_sub_cancel_left, inv_one, one_smul,
    intervalIntegral.integral_of_le (le_add_of_nonneg_right zero_le_one),
    ← integral_Ico_eq_integral_Ioc, he] at hp
  have hi := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable v)).mp (Lp.memLp v)
  have hh := congrArg ENNReal.ofReal hp.tsum_eq
  rw [ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hp.summable,
    ofReal_integral_eq_lintegral_ofReal (hi.restrict (s := S))
      (ae_of_all _ fun _ => sq_nonneg _)] at hh
  simpa only [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm] using hh

theorem integral_scaled (f : H) (hS : MeasurableSet S) (J : ℕ) :
    (∫⁻ x in S, ‖f ((2:ℝ)^J * x)‖ₑ ^ 2) =
      ((2 : ℝ≥0∞) ^ J)⁻¹ * ∫⁻ y in scale J S, ‖f y‖ₑ ^ 2 := by
  let F := (scale J S).indicator (fun y => ‖f y‖ₑ ^ 2)
  have hm : Measurable F :=
    ((Lp.stronglyMeasurable f).measurable.enorm.pow_const _).indicator (measurable_scale J hS)
  have hp : (0 : ℝ) < 2 ^ J := pow_pos zero_lt_two _
  have he : S.indicator (fun x => ‖f ((2:ℝ)^J * x)‖ₑ ^ 2) = fun x => F ((2:ℝ)^J * x) := by
    ext x
    by_cases h : x ∈ S <;> simp [F, mem_scale, h]
  rw [← lintegral_indicator hS, he]
  change (∫⁻ x : ℝ, F (((2:ℝ)^J) • x)) = _
  rw [← lintegral_map hm (measurable_const_smul ((2:ℝ)^J)),
    Measure.map_addHaar_smul volume hp.ne', Module.finrank_self, pow_one,
    abs_of_pos (inv_pos.mpr hp), ENNReal.ofReal_inv_of_pos hp, ENNReal.ofReal_pow zero_lt_two.le,
    ENNReal.ofReal_ofNat, lintegral_smul_measure, smul_eq_mul]
  unfold F
  rw [lintegral_indicator (measurable_scale J hS)]

theorem integral_low (f : H) (hS : MeasurableSet S) (j : ℕ) :
    (∫⁻ x in S, ‖D (negative j) f x‖ₑ ^ 2) = ∫⁻ y in scale (j+1) S, ‖f y‖ₑ ^ 2 := by
  have he : ⇑(D (negative j) f) =ᵐ[volume] fun x =>
      Real.sqrt ((2:ℝ)^(j+1)) • f ((2:ℝ)^(j+1)*x) := by
    simpa only [negative, neg_neg, ← Int.natCast_succ, zpow_natCast] using D_apply (negative j) f
  have hm : Measurable (fun x => ‖f ((2:ℝ)^(j+1)*x)‖ₑ ^ 2) :=
    ((Lp.stronglyMeasurable f).measurable.comp (measurable_const.mul measurable_id)).enorm.pow_const _
  calc
    _ = ∫⁻ x in S, (2:ℝ≥0∞)^(j+1) * ‖f ((2:ℝ)^(j+1)*x)‖ₑ ^ 2 := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_of_ae he] with x hx
      rw [hx, ← ofReal_norm, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
        ENNReal.ofReal_mul (Real.sqrt_nonneg _), mul_pow,
        ← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt (by positivity),
        ENNReal.ofReal_pow zero_lt_two.le, ENNReal.ofReal_ofNat, ofReal_norm]
    _ = _ := by
      rw [lintegral_const_mul _ hm, integral_scaled f hS, ENNReal.mul_inv_cancel_left
        (pow_ne_zero _ two_ne_zero) (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)]

theorem norm_sq_lintegral (f : H) : (∫⁻ x, ‖f x‖ₑ ^ 2) = ‖f‖ₑ ^ 2 := by
  have h : eLpNorm f 2 volume ^ 2 = ∫⁻ x, ‖f x‖ₑ ^ 2 := by
    simpa using eLpNorm_nnreal_pow_eq_lintegral (p := 2) two_ne_zero (Lp.aestronglyMeasurable f)
  rw [← h, Lp.enorm_def]

/-- On a translated unit cell, an indicator-modulus test vector supported on
a set with disjoint dyadic dilates identifies the local spectral integral,
provided integer modulation leaves its projection energy unchanged. -/
theorem averaging (f g : H) {S : Set ℝ} (hS : MeasurableSet S) (k : ℤ)
    (hs : ∀ x ∈ S, x - (k : ℝ) ∈ Fiber.cell)
    (hd : Pairwise (fun i j : ℕ => Disjoint (scale i S) (scale j S)))
    (hg : ∀ᵐ x ∂volume, ‖g x‖ = S.indicator (fun _ => (1:ℝ)) x)
    (hi : ∀ l : ℤ, lowEnergy f (modulate l g) = lowEnergy f g) :
    lowEnergy f g = ∫⁻ x in S, spectralSum f x := by
  let a := (k : ℝ) - 1/2
  have hcell : S ⊆ Ico a (a+1) := by
    intro x hx
    obtain ⟨hl, hr⟩ := hs x hx
    unfold a
    constructor <;> linarith
  let c (j : ℕ) (n : ℤ) := ‖fourierCoeffOn (lt_add_of_pos_right a zero_lt_one)
    (sample S g (D (negative j) f)) n‖ₑ ^ 2
  have hmass (j : ℕ) : ∑' n, c j n = ∫⁻ y in scale (j+1) S, ‖f y‖ₑ ^ 2 :=
    (sample_parseval hS hcell hg _).trans (integral_low f hS j)
  have hsum : ∑' j, ∑' n, c j n ≠ ∞ := by
    have hdis : Pairwise (fun i j : ℕ => Disjoint (scale (i+1) S) (scale (j+1) S)) :=
      fun _ _ h => hd (fun h' => h (Nat.succ.inj h'))
    simp_rw [hmass]
    rw [← lintegral_iUnion (fun j => measurable_scale (j+1) hS) hdis]
    exact ((setLIntegral_le_lintegral _ _).trans_lt
      ((norm_sq_lintegral f).trans_lt (ENNReal.pow_lt_top (n := 2) enorm_lt_top))).ne
  have hconst (l : ℤ) : ∑' j, residue (j+1) (c j) l = lowEnergy f g := by
    rw [← hi l]
    refine tsum_congr fun j => tsum_congr fun m => ?_
    unfold c
    rw [inner_sample hcell hg]
  rw [invariant_sum c _ hsum hconst]
  unfold spectralSum
  rw [lintegral_tsum (f := fun (j : ℕ) (x : ℝ) => ‖f ((2:ℝ)^(j+1)*x)‖ₑ ^ 2)
    (fun j => (((Lp.stronglyMeasurable f).measurable.comp
      (measurable_const.mul measurable_id)).enorm.pow_const _).aemeasurable)]
  exact tsum_congr fun j => by rw [hmass j, integral_scaled f hS]

end Wavelets.Exchange
