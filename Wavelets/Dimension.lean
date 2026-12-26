module

public import Wavelets.Spectral
public import Wavelets.Core
public import Wavelets.FiniteTrace

/-!
## Dimension of the wavelet core

The spectral function has total mass equal to the squared norm of the
generator. Its periodization is thus finite almost everywhere. The
diagonal formula and the trace of an orthogonal projection then identify
the dimension with the rank of the fiber, with no uniform bound on rank.
-/

@[expose] public section
noncomputable section

namespace Wavelets

open MeasureTheory Set Filter FourierTransform
open scoped ENNReal FourierTransform

/-- The integer period is exact for the chosen representatives. -/
theorem dimension_period (ψ : H) (ξ : ℝ) (k : ℤ) :
    dimension ψ (ξ + (k:ℝ)) = dimension ψ ξ := by
  refine tsum_congr fun j => ?_
  exact Exchange.per_periodic
    (fun x => ENNReal.ofReal (‖(𝓕 ψ : H) ((2 : ℝ) ^ (j+1) * x)‖ ^ 2)) ξ k

theorem dimension_as_sum (f : H) (ξ : ℝ) :
    dimension (𝓕⁻ f) ξ = ∑' k : ℤ, spectralSum f (ξ + (k : ℝ)) := by
  unfold dimension spectralSum
  rw [fourier_fourierInv_eq]
  simp only [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  exact ENNReal.tsum_comm

theorem spectral_integral (f : H) : (∫⁻ x, spectralSum f x) = ‖f‖ₑ ^ 2 := by
  have he (j : ℕ) :
      (∫⁻ x, ‖f ((2 : ℝ) ^ (j+1)*x)‖ₑ ^ 2) = (2⁻¹ : ℝ≥0∞)^(j+1) * ‖f‖ₑ ^ 2 := by
    have hu : Exchange.scale (j+1) univ = univ := by
      exact eq_univ_of_forall fun x => ⟨x / (2 : ℝ)^(j+1), mem_univ _,
        mul_div_cancel₀ _ (pow_ne_zero _ two_ne_zero)⟩
    simpa only [hu, setLIntegral_univ, ENNReal.inv_pow, Exchange.norm_sq_lintegral] using
      Exchange.integral_scaled f MeasurableSet.univ (j+1)
  unfold spectralSum
  rw [lintegral_tsum (f := fun (j : ℕ) (x : ℝ) => ‖f ((2:ℝ)^(j+1)*x)‖ₑ ^ 2)
    (fun j => (((Lp.stronglyMeasurable f).measurable.comp
      (measurable_const.mul measurable_id)).enorm.pow_const _).aemeasurable)]
  simp_rw [he]
  rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric_add_one, ENNReal.one_sub_inv_two, inv_inv,
    ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]

theorem dimension_integral (f : H) :
    (∫⁻ ξ, dimension (𝓕⁻ f) ξ ∂Fiber.base) = ‖f‖ₑ ^ 2 := by
  simp_rw [dimension_as_sum]
  exact (Fiber.lintegral_cell (measurable_spectralSum f)).symm.trans (spectral_integral f)

theorem dimension_finite (f : H) : ∀ᵐ ξ ∂Fiber.base, dimension (𝓕⁻ f) ξ ≠ ∞ := by
  have hm : Measurable (dimension (𝓕⁻ f)) := by
    rw [funext (dimension_as_sum f)]
    exact Measurable.tsum fun k => (measurable_spectralSum f).comp
      (measurable_id.add_const (k:ℝ))
  exact (ae_lt_top hm ((dimension_integral f).trans_ne
    (ENNReal.pow_lt_top (n := 2) enorm_lt_top).ne)).mono fun _ h => h.ne

/-- For any range function representing the projection on the negative-scale
core, its dimension agrees a.e. with the wavelet dimension function. -/
theorem projection_dimension {f : H} (hf : BasisFor f)
    (J : ℝ → Submodule ℂ Fiber.H) [∀ ξ, (J ξ).HasOrthogonalProjection]
    (hJ : Projects (core f) J) :
    ∀ᵐ ξ ∂Fiber.base, FiniteDimensional ℂ (J ξ) ∧
      (Module.finrank ℂ (J ξ) : ℝ≥0∞) = dimension (𝓕⁻ f) ξ := by
  filter_upwards [spectral_identity hJ hf.projected_energy hf.energy_invariant,
    dimension_finite f] with ξ hξ hfin
  have he : ∑' k, diag (J ξ) k = dimension (𝓕⁻ f) ξ :=
    (tsum_congr hξ).trans (dimension_as_sum f ξ).symm
  obtain ⟨hfd, htr⟩ := Fiber.trace_rank (J ξ) (he.trans_ne hfin)
  exact ⟨hfd, htr.symm.trans he⟩

end Wavelets
