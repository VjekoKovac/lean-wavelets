module

public import Wavelets.Range

/-!
## The two-scale relation for the deformed fibers

The real diagonal flow is self-adjoint. On the frequency line multiplication
by a nonnegative power of absolute sinc commutes with the wavelet dilation
up to a periodic mask. On every regular fiber the mask acts by a single
nonzero scalar, so it leaves orthogonality to each fiber space unchanged.
-/

@[expose] public section
noncomputable section

namespace Wavelets

open MeasureTheory Submodule Filter
open scoped ENNReal NNReal InnerProductSpace lp

namespace Fiber.Weights

variable {σ : ℕ ≃ ℤ} (w : Weights σ)

theorem flow_adjoint (t : ℝ≥0) (x y : Fiber.H) :
    ⟪w.flow t x, y⟫_ℂ = ⟪x, w.flow t y⟫_ℂ := by
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  refine tsum_congr fun k => ?_
  rw [flow_apply, flow_apply, RCLike.inner_apply, RCLike.inner_apply, map_mul, Complex.conj_ofReal]
  ring

theorem perp_deform (J : Submodule ℂ Fiber.H) (t : ℝ≥0) (x : Fiber.H) :
    x ∈ (w.deform J t)ᗮ ↔ w.flow t x ∈ Jᗮ := by
  rw [mem_orthogonal, mem_orthogonal]
  constructor
  · intro h y hy
    rw [← w.flow_adjoint]
    exact h _ (mem_map.mpr ⟨y, hy, rfl⟩)
  · rintro h _ ⟨y, hy, rfl⟩
    rw [w.flow_adjoint]
    exact h _ hy

end Fiber.Weights

open Fiber (mask symbol fiberize base)

theorem power_mem {b : ℝ → ℝ} (hb : Continuous b)
    (h : ∀ x, 0 ≤ b x ∧ b x ≤ 1) (t : ℝ≥0) (g : H) :
    MemLp (fun x => ((b x ^ (t:ℝ) : ℝ) : ℂ) * g x) 2 volume := by
  have hm := (hb.measurable.pow_const (t:ℝ)).complex_ofReal.mul
    (Lp.stronglyMeasurable g).measurable
  refine (Lp.memLp g).of_le hm.aestronglyMeasurable (ae_of_all _ fun x => ?_)
  rw [norm_mul, Complex.norm_of_nonneg (Real.rpow_nonneg (h x).1 _)]
  exact mul_le_of_le_one_left (norm_nonneg _) (Real.rpow_le_one (h x).1 (h x).2 t.2)

theorem mask_continuous : Continuous mask :=
  (Real.continuous_cos.comp (continuous_id.mul continuous_const)).abs

theorem mask_range (x : ℝ) : 0 ≤ mask x ∧ mask x ≤ 1 :=
  ⟨abs_nonneg _, Real.abs_cos_le_one _⟩

theorem mask_regular {ξ : ℝ} (h : Fiber.Regular ξ) : 0 < mask ξ := by
  unfold mask
  apply abs_pos.mpr
  apply (Real.cos_pos_of_mem_Ioo _).ne'
  apply abs_lt.mp
  rw [abs_mul, abs_of_pos Real.pi_pos]
  exact (mul_lt_mul_of_pos_right h.2 Real.pi_pos).trans_eq (by ring)

/-- Multiplication by |sinc(πx)|^t in the Fourier model. -/
def sincPower (t : ℝ≥0) (g : H) : H :=
  (power_mem Fiber.symbol_continuous Fiber.symbol_range t g).toLp _

/-- Multiplication by the periodic factor |cos(πx)|^t. -/
def maskPower (t : ℝ≥0) (g : H) : H :=
  (power_mem mask_continuous mask_range t g).toLp _

theorem sincPower_apply (t : ℝ≥0) (g : H) :
    ⇑(sincPower t g) =ᵐ[volume] fun x => ((symbol x ^ (t:ℝ) : ℝ) : ℂ) * g x :=
  (power_mem Fiber.symbol_continuous Fiber.symbol_range t g).coeFn_toLp

theorem maskPower_apply (t : ℝ≥0) (g : H) :
    ⇑(maskPower t g) =ᵐ[volume] fun x => ((mask x ^ (t:ℝ) : ℝ) : ℂ) * g x :=
  (power_mem mask_continuous mask_range t g).coeFn_toLp

theorem sincPower_D (t : ℝ≥0) (g : H) :
    sincPower t (D 1 g) = D 1 (maskPower t (sincPower t g)) := by
  let a := (2 : ℝ)^(-(1:ℤ))
  have ha : a ≠ 0 := zpow_ne_zero _ two_ne_zero
  have he (x : ℝ) : symbol x = mask (a*x) * symbol (a*x) := by
    rw [← Fiber.symbol_scale, ← mul_assoc, show (2:ℝ)*a = 1 by simp [a], one_mul]
  apply Lp.ext
  filter_upwards [sincPower_apply t (D 1 g), D_apply 1 g, D_apply 1 (maskPower t (sincPower t g)),
    (qmp ha).ae (maskPower_apply t (sincPower t g)), (qmp ha).ae (sincPower_apply t g)]
    with x h₁ h₂ h₃ h₄ h₅
  rw [h₁, h₂, h₃, h₄, h₅, he, Real.mul_rpow (mask_range _).1 (Fiber.symbol_range _).1,
    Complex.ofReal_mul, mul_assoc, mul_smul_comm, mul_smul_comm]

theorem maskPower_fiber (t : ℝ≥0) (g : H) :
    ∀ᵐ ξ ∂base, fiberize (maskPower t g) ξ =
      ((mask ξ ^ (t:ℝ) : ℝ) : ℂ) • fiberize g ξ := by
  filter_upwards [Fiber.fiberize_apply (maskPower t g), Fiber.fiberize_apply g,
    Fiber.ae_cell_iff.mp (maskPower_apply t g)] with ξ hx hy hz
  apply lp.ext
  funext k
  have hp : mask (ξ + k) = mask ξ := by simpa using Fiber.mask_periodic.int_mul k ξ
  rw [lp.coeFn_smul, Pi.smul_apply, hx, hy, hz, hp, smul_eq_mul]

theorem maskPower_perp (J : Bundle) (t : ℝ≥0) (g : H) :
    (∀ᵐ ξ ∂base, fiberize (maskPower t g) ξ ∈ (J ξ)ᗮ) ↔
      (∀ᵐ ξ ∂base, fiberize g ξ ∈ (J ξ)ᗮ) := by
  apply eventually_congr
  filter_upwards [maskPower_fiber t g, Fiber.regular_ae] with ξ he hξ
  rw [he, Submodule.smul_mem_iff _ (Complex.ofReal_ne_zero.mpr
    (Real.rpow_pos_of_pos (mask_regular hξ) (t:ℝ)).ne')]

variable (A : Fiber.Field ℝ)
  (hw : ∀ᵐ ξ ∂base, ∀ k, (A.w ξ).a k = symbol (ξ + k))

include hw in
theorem sincPower_fiber (t : ℝ≥0) (g : H) :
    ∀ᵐ ξ ∂base, fiberize (sincPower t g) ξ = (A.w ξ).flow t (fiberize g ξ) := by
  filter_upwards [hw, Fiber.fiberize_apply (sincPower t g), Fiber.fiberize_apply g,
    Fiber.ae_cell_iff.mp (sincPower_apply t g)] with ξ hw' hx hy hz
  apply lp.ext
  funext k
  rw [Fiber.Weights.flow_apply, hw', hx, hy, hz]

include hw in
theorem sincPower_perp (J : Bundle) (t : ℝ≥0) (g : H) :
    (∀ᵐ ξ ∂base, fiberize g ξ ∈ ((A.w ξ).deform (J ξ) t)ᗮ) ↔
      (∀ᵐ ξ ∂base, fiberize (sincPower t g) ξ ∈ (J ξ)ᗮ) := by
  apply eventually_congr
  filter_upwards [sincPower_fiber A hw t g] with ξ he
  rw [Fiber.Weights.perp_deform, he]

include hw in
/-- At every finite nonnegative time, the deformed core and its extension
have the same dilation relation as at time zero. -/
theorem sinc_dilate (J F : Bundle)
    (he : ∀ g, (∀ᵐ ξ ∂base, fiberize (D 1 g) ξ ∈ (F ξ)ᗮ) ↔
      (∀ᵐ ξ ∂base, fiberize g ξ ∈ (J ξ)ᗮ)) (t : ℝ≥0) (g : H) :
    (∀ᵐ ξ ∂base, fiberize (D 1 g) ξ ∈ ((A.w ξ).deform (F ξ) t)ᗮ) ↔
      (∀ᵐ ξ ∂base, fiberize g ξ ∈ ((A.w ξ).deform (J ξ) t)ᗮ) := by
  rw [sincPower_perp A hw F, sincPower_perp A hw J, sincPower_D, he, maskPower_perp]

end Wavelets
