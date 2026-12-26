/-
L¹ uniqueness arguments adapted from Tau Ceti, copyright (c) 2026 The Tau Ceti contributors.
Released under Apache 2.0. See NOTICE for the original sources and changes.
-/
module

public import Wavelets.Operators
public import Wavelets.FiniteIsometry
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed

/-! # Fourier duality for shift-invariant spaces

The fiberwise inner product is only integrable in general. To detect it by
its Fourier coefficients we first prove uniqueness in L¹ using uniform density
of trigonometric polynomials and continuous approximation of closed sets.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate BoundedContinuousFunction

namespace Wavelets

namespace Duality

/-- Specialization of Tau Ceti's continuous-test argument to the unit circle.
The integral functional is built explicitly with mathlib's linear map API. -/
theorem circle_zero {f : UnitAddCircle → ℂ} (hf : Integrable f)
    (h : ∀ k : ℤ, ∫ z, fourier k z * f z = 0) : f =ᵐ[volume] 0 := by
  have hint (φ : C(UnitAddCircle, ℂ)) : Integrable (fun z => φ z * f z) :=
    hf.bdd_mul φ.continuous.aestronglyMeasurable (ae_of_all _ φ.norm_coe_le_norm)
  let L : C(UnitAddCircle, ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun φ => ∫ z, φ z * f z
      map_add' := fun φ ψ => by
        simp only [ContinuousMap.add_apply, add_mul, integral_add (hint φ) (hint ψ)]
      map_smul' := fun c φ => by
        simp only [ContinuousMap.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul,
          RingHom.id_apply] }
  have hb (φ : C(UnitAddCircle, ℂ)) : ‖L φ‖ ≤ (∫ z, ‖f z‖) * ‖φ‖ := by
    change ‖∫ z, φ z * f z‖ ≤ _
    rw [mul_comm, ← integral_const_mul]
    refine norm_integral_le_of_norm_le (hf.norm.const_mul _) (ae_of_all _ fun z => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (φ.norm_coe_le_norm z) (norm_nonneg _)
  have he : L.mkContinuous _ hb = 0 := by
    refine ContinuousLinearMap.ext_on
      (Submodule.dense_iff_topologicalClosure_eq_top.mpr span_fourier_closure_eq_top) ?_
    rintro _ ⟨k,rfl⟩
    exact h k
  have hφ (φ : UnitAddCircle →ᵇ ℝ) : ∫ z, φ z • f z = 0 := by
    let ψ : C(UnitAddCircle, ℂ) := ⟨fun z => (φ z : ℂ), Complex.continuous_ofReal.comp φ.continuous⟩
    have hh : ∫ z, (φ z : ℂ) * f z = 0 :=
      show (L.mkContinuous _ hb) ψ = 0 by rw [he, zero_apply]
    simpa only [Complex.real_smul] using hh
  refine ae_eq_zero_of_forall_setIntegral_isClosed_eq_zero hf fun F hF => ?_
  let φ (n : ℕ) : UnitAddCircle →ᵇ ℝ := (hF.apprSeq n).comp _ NNReal.isometry_coe.lipschitzWith
  have hp (n : ℕ) (z : UnitAddCircle) : φ n z = hF.apprSeq n z := rfl
  have hlim : Tendsto (fun n => ∫ z, φ n z • f z) atTop (𝓝 (∫ z in F, f z)) := by
    rw [← integral_indicator hF.measurableSet]
    refine tendsto_integral_of_dominated_convergence (fun z => ‖f z‖)
      (fun n => (φ n).continuous.aestronglyMeasurable.smul hf.aestronglyMeasurable) hf.norm
      (fun n => ae_of_all _ fun z => ?_) (ae_of_all _ fun z => ?_)
    · rw [norm_smul, hp, Real.norm_of_nonneg (NNReal.coe_nonneg _)]
      exact mul_le_of_le_one_left (norm_nonneg _)
        (NNReal.coe_le_one.mpr (HasOuterApproxClosed.apprSeq_apply_le_one hF n z))
    · have hz := (NNReal.continuous_coe.tendsto _).comp
        (tendsto_pi_nhds.mp (HasOuterApproxClosed.tendsto_apprSeq hF) z)
      by_cases hzF : z ∈ F <;> simpa [hp,hzF] using hz.smul_const (f z)
  simp only [hφ] at hlim
  exact tendsto_nhds_unique hlim tendsto_const_nhds

abbrev a : ℝ := -(1/2)

theorem base_eq : Fiber.base = volume.restrict (Ioc a (a+1)) := by
  rw [show a+1 = (1/2:ℝ) by norm_num [a]]
  exact Measure.restrict_congr_set Ico_ae_eq_Ioc

theorem finite_base : IsFiniteMeasure Fiber.base :=
  isFiniteMeasure_restrict.mpr (by simp [Fiber.cell, Real.volume_Ico])

/-- L¹ uniqueness on the actual half-open base used for fiberization. -/
theorem cell_zero {f : ℝ → ℂ} (hf : Integrable f Fiber.base)
    (h : ∀ k : ℤ, ∫ x, fourier k (x : UnitAddCircle) * f x ∂Fiber.base = 0) :
    f =ᵐ[Fiber.base] 0 := by
  rw [base_eq] at hf h ⊢
  let F : UnitAddCircle → ℂ := AddCircle.liftIoc 1 a f
  have he : (fun x : ℝ => F x) =ᵐ[volume.restrict (Ioc a (a+1))] f := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact AddCircle.liftIoc_coe_apply hx
  have hm : Integrable F :=
    ((measurePreserving_subtype_coe measurableSet_Ioc).comp
      (AddCircle.measurePreserving_equivIoc 1)).integrable_comp_of_integrable hf
  have hz : F =ᵐ[volume] 0 := by
    apply circle_zero hm
    intro k
    rw [← AddCircle.integral_preimage 1 a, ← h k]
    apply integral_congr_ae
    filter_upwards [he] with x hx
    rw [hx]
  exact he.symm.trans ((AddCircle.measurePreserving_mk 1 a).quasiMeasurePreserving.ae_eq_comp hz)

/-- Integral of a single character over the unit cell. -/
theorem integral_fourier (k : ℤ) :
    ∫ x : ℝ, fourier k (x : UnitAddCircle) ∂Fiber.base = if k = 0 then 1 else 0 := by
  rw [base_eq, AddCircle.integral_preimage 1 a (fourier k)]
  have he := orthonormal_iff_ite.mp (@orthonormal_fourier 1 _) 0 k
  rw [ContinuousMap.inner_toLp, AddCircle.integral_haarAddCircle] at he
  simpa only [inv_one, one_smul, fourier_zero, map_one, mul_one, eq_comm (a := (0 : ℤ))] using he

end Duality

theorem fiberize_M (k : ℤ) (g : H) :
    ∀ᵐ ξ ∂Fiber.base, Fiber.fiberize (M k g) ξ = character k ξ • Fiber.fiberize g ξ := by
  filter_upwards [Fiber.fiberize_apply (M k g), Fiber.fiberize_apply g,
    Fiber.ae_cell_iff.mp (modulate_apply k g)] with ξ hm hg hh
  apply lp.ext
  funext i
  rw [lp.coeFn_smul, Pi.smul_apply, hm, hg, M_apply, hh, character_period]
  rfl

theorem inner_M (k : ℤ) (g h : H) :
    ⟪M k g, h⟫_ℂ = ∫ ξ : ℝ, fourier k (ξ : UnitAddCircle) *
      ⟪Fiber.fiberize g ξ, Fiber.fiberize h ξ⟫_ℂ ∂Fiber.base := by
  rw [← Fiber.fiberize.inner_map_map (M k g), L2.inner_def]
  apply integral_congr_ae
  filter_upwards [fiberize_M k g] with ξ hξ
  rw [hξ, inner_smul_left, character, fourier_neg, starRingEnd_self_apply]

/-- Testing against all modulations detects orthogonality in almost every fiber. -/
theorem modulation_orthogonal (g h : H) :
    (∀ k, ⟪M k g, h⟫_ℂ = 0) ↔
      ∀ᵐ ξ ∂Fiber.base, ⟪Fiber.fiberize g ξ, Fiber.fiberize h ξ⟫_ℂ = 0 := by
  simp_rw [inner_M]
  constructor
  · intro hm
    exact Duality.cell_zero (L2.integrable_inner (𝕜 := ℂ) _ _) hm
  · intro hm k
    apply integral_eq_zero_of_ae
    filter_upwards [hm] with ξ hξ
    rw [hξ,mul_zero]
    rfl

/-- The modulation system is orthonormal exactly when the fibers have unit length. -/
theorem modulation_onb (g : H) :
    Orthonormal ℂ (fun k => M k g) ↔
      ∀ᵐ ξ ∂Fiber.base, ‖Fiber.fiberize g ξ‖ = 1 := by
  let f := fun ξ => ⟪Fiber.fiberize g ξ, Fiber.fiberize g ξ⟫_ℂ
  have hf : Integrable f Fiber.base := L2.integrable_inner _ _
  have := Duality.finite_base
  have he (ξ : ℝ) : f ξ = 1 ↔ ‖Fiber.fiberize g ξ‖ = 1 := by
    simp only [f, inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow,
      Complex.ofReal_eq_one]
    constructor
    · intro h
      nlinarith [norm_nonneg (Fiber.fiberize g ξ)]
    · intro h; rw [h,one_pow]
  rw [orthonormal_iff_ite]
  constructor
  · intro hm
    have hz : (fun ξ => f ξ - 1) =ᵐ[Fiber.base] 0 := by
      apply Duality.cell_zero (hf.sub (integrable_const 1))
      intro k
      have hh := hm k 0
      rw [M_zero, inner_M] at hh
      have hc : Continuous (fun ξ : ℝ => fourier k (ξ : UnitAddCircle)) :=
        (fourier k).continuous.comp (AddCircle.continuous_mk' 1)
      have hi : Integrable (fun ξ : ℝ => fourier k (ξ : UnitAddCircle)) Fiber.base :=
        Integrable.of_bound hc.aestronglyMeasurable 1 (ae_of_all _ fun ξ => (Circle.norm_coe _).le)
      have hip := hf.bdd_mul hc.aestronglyMeasurable
        (c := 1) (ae_of_all _ fun ξ => (Circle.norm_coe _).le)
      simp only [Pi.sub_apply, mul_sub, mul_one]
      rw [integral_sub hip hi, Duality.integral_fourier, sub_eq_zero]
      exact hh
    filter_upwards [hz] with ξ hξ
    exact (he ξ).mp (sub_eq_zero.mp hξ)
  · intro hm i j
    rw [← (M (-j)).inner_map_map (M i g), ← M_add, ← M_add, neg_add_cancel, M_zero, inner_M]
    have h : -j+i = 0 ↔ i = j := by omega
    simp only [← h]
    rw [← Duality.integral_fourier]
    apply integral_congr_ae
    filter_upwards [hm] with ξ hξ
    exact congrArg (fun z => fourier (-j+i) (ξ : UnitAddCircle) * z) ((he ξ).mpr hξ) |>.trans
      (mul_one _)

end Wavelets
