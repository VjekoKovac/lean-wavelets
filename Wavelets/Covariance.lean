/-
Dilation proof adapted from Tau Ceti, copyright (c) 2026 The Tau Ceti contributors.
Released under Apache 2.0. See NOTICE for the original sources and changes.
-/
module

public import Wavelets.Atoms

/-! # Fourier covariance of the dyadic affine system
First work with Schwartz functions, then use density and Plancherel.
This avoids assuming that an arbitrary wavelet belongs to L¹.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter
open scoped FourierTransform SchwartzMap InnerProductSpace

namespace Wavelets

private theorem scale_integral {a : ℝ} (ha : 0 < a) (f : ℝ → ℂ) (w : ℝ) :
    𝓕 (fun x => Real.sqrt a • f (a * x)) w =
      Real.sqrt a⁻¹ • 𝓕 f (a⁻¹ * w) := by
  rw [Real.fourier_real_eq, Real.fourier_real_eq]
  let g : ℝ → ℂ := fun x => Real.fourierChar (-(x * (a⁻¹ * w))) • f x
  calc
    _ = ∫ x : ℝ, Real.sqrt a • g (a*x) := by
      apply integral_congr_ae
      filter_upwards with x
      dsimp only [g]
      rw [show (a*x)*(a⁻¹*w) = x*w by field_simp, smul_comm]
    _ = _ := by
      rw [integral_smul, Measure.integral_comp_mul_left g, abs_of_pos (inv_pos.mpr ha),
        smul_smul, Real.sqrt_inv, show Real.sqrt a * a⁻¹ = (Real.sqrt a)⁻¹ by
          have hp := Real.sqrt_pos.mpr ha
          field_simp
          exact Real.sq_sqrt ha.le]

private theorem scale_schwartz {a : ℝ} (ha : 0 < a) (φ : 𝓢(ℝ, ℂ)) :
    𝓕 (stretch ha (φ.toLp 2)) =
      stretch (inv_pos.mpr ha) (𝓕 (φ.toLp 2 : H)) := by
  let e : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.smulLeft (Units.mk0 a ha.ne')
  let ψ : 𝓢(ℝ, ℂ) := Real.sqrt a • SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e φ
  have he : stretch ha (φ.toLp 2) = ψ.toLp 2 := by
    refine Lp.ext ?_
    filter_upwards [stretch_apply ha (φ.toLp 2), ψ.coeFn_toLp 2 volume,
      (qmp ha.ne').ae (φ.coeFn_toLp 2 volume)] with x h₁ h₂ h₃
    rw [h₁, h₂, h₃]
    rfl
  rw [he, SchwartzMap.toLp_fourier_eq, SchwartzMap.toLp_fourier_eq]
  refine Lp.ext ?_
  filter_upwards [(𝓕 ψ).coeFn_toLp 2 volume, stretch_apply (inv_pos.mpr ha) ((𝓕 φ).toLp 2),
    (qmp (inv_ne_zero ha.ne')).ae ((𝓕 φ).coeFn_toLp 2 volume)] with x h₁ h₂ h₃
  rw [h₁, h₂, h₃, SchwartzMap.fourier_coe, SchwartzMap.fourier_coe]
  exact scale_integral ha φ x

/-- On L² the normalized dilation becomes the reciprocal dilation. -/
theorem fourier_stretch {a : ℝ} (ha : 0 < a) (f : H) :
    𝓕 (stretch ha f) = stretch (inv_pos.mpr ha) (𝓕 f) := by
  have hc : Continuous (fun g : H => (𝓕 g : H)) := (Lp.fourierTransformₗᵢ ℝ ℂ).continuous
  exact congrFun ((SchwartzMap.denseRange_toLpCLM (F := ℂ) (E := ℝ) (p := 2) (μ := volume)
    ENNReal.ofNat_ne_top).equalizer (hc.comp (stretch ha).continuous)
      ((stretch (inv_pos.mpr ha)).continuous.comp hc) (funext fun φ => scale_schwartz ha φ)) f

def character (k : ℤ) (x : ℝ) : ℂ := fourier (-k) (x : AddCircle (1 : ℝ))

theorem norm_character (k : ℤ) (x : ℝ) : ‖character k x‖ = 1 := by
  rw [character, fourier_apply]
  exact Circle.norm_coe _

theorem mod_mem (k : ℤ) (f : H) : MemLp (fun x => character k x * f x) 2 volume := by
  have hc : Continuous (character k) := (fourier (-k)).continuous.comp (by fun_prop)
  refine (Lp.memLp f).of_le (hc.aestronglyMeasurable.mul (Lp.aestronglyMeasurable f)) ?_
  filter_upwards with x
  simp [norm_character]

def modulate (k : ℤ) (f : H) : H := (mod_mem k f).toLp _

theorem modulate_apply (k : ℤ) (f : H) :
    ⇑(modulate k f) =ᵐ[volume] fun x => character k x * f x :=
  (mod_mem k f).coeFn_toLp

theorem continuous_modulate (k : ℤ) : Continuous (modulate k) := by
  refine LipschitzWith.continuous (K := 1) (LipschitzWith.of_dist_le_mul fun f g => ?_)
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [Lp.coeFn_sub (modulate k f) (modulate k g), Lp.coeFn_sub f g,
    modulate_apply k f, modulate_apply k g] with x h₁ h₂ h₃ h₄
  simp only [Pi.sub_apply] at *
  rw [h₁, h₂, h₃, h₄, ← mul_sub, norm_mul, norm_character, one_mul]

private theorem shift_integral (k : ℤ) (f : ℝ → ℂ) (w : ℝ) :
    𝓕 (fun x => f (x - (k : ℝ))) w = character k w * 𝓕 f w := by
  rw [Real.fourier_real_eq_integral_exp_smul, Real.fourier_real_eq_integral_exp_smul,
    ← integral_const_mul, ← integral_sub_right_eq_self (fun v : ℝ =>
      character k w * (Complex.exp (↑(-2 * Real.pi * v * w) * Complex.I) • f v)) (k : ℝ)]
  apply integral_congr_ae
  filter_upwards with x
  rw [character, fourier_coe_apply, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← Complex.exp_add]
  push_cast
  ring_nf

private theorem shift_schwartz (k : ℤ) (φ : 𝓢(ℝ, ℂ)) :
    𝓕 (shift k (φ.toLp 2)) = modulate k (𝓕 (φ.toLp 2 : H)) := by
  let ψ := SchwartzMap.compSubConstCLM ℂ (k : ℝ) φ
  have he : shift k (φ.toLp 2) = ψ.toLp 2 := by
    refine Lp.ext ?_
    filter_upwards [shift_apply k (φ.toLp 2), ψ.coeFn_toLp 2 volume,
      (measurePreserving_sub_right volume (k : ℝ)).quasiMeasurePreserving.ae
        (φ.coeFn_toLp 2 volume)] with x h₁ h₂ h₃
    rw [h₁, h₂, h₃]
    rfl
  rw [he, SchwartzMap.toLp_fourier_eq, SchwartzMap.toLp_fourier_eq]
  refine Lp.ext ?_
  filter_upwards [(𝓕 ψ).coeFn_toLp 2 volume, modulate_apply k ((𝓕 φ).toLp 2),
    (𝓕 φ).coeFn_toLp 2 volume] with x h₁ h₂ h₃
  rw [h₁, h₂, h₃, SchwartzMap.fourier_coe, SchwartzMap.fourier_coe]
  exact shift_integral k φ x

theorem fourier_shift (k : ℤ) (f : H) :
    𝓕 (shift k f) = modulate k (𝓕 f) := by
  have hc : Continuous (fun g : H => (𝓕 g : H)) := (Lp.fourierTransformₗᵢ ℝ ℂ).continuous
  exact congrFun ((SchwartzMap.denseRange_toLpCLM (F := ℂ) (E := ℝ) (p := 2) (μ := volume)
    ENNReal.ofNat_ne_top).equalizer (hc.comp (shift k).continuous)
      ((continuous_modulate k).comp hc) (funext fun φ => shift_schwartz k φ)) f

theorem fourier_atom (j k : ℤ) (f : H) :
    𝓕 (atom j k f) =
      stretch (show (0:ℝ) < 2 ^ (-j) by positivity) (modulate k (𝓕 f)) := by
  unfold atom
  simp only [fourier_stretch, fourier_shift, zpow_neg]

end Wavelets
