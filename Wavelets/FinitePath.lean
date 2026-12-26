module

public import Wavelets.FiniteField
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Continuity of the section path and of its inverse fiberization

Section 4 of *Wavelets Connectivity Problem*. The uniform constant four
dominates squared distances between unit vectors. There is no uniform
bound on the dimension of the subspaces or on convergence rates.
-/

@[expose] public section

noncomputable section
namespace Wavelets.Fiber

open Filter Topology MeasureTheory
open scoped ENNReal NNReal lp InnerProductSpace unitInterval FourierTransform

/-- A parameter on the unit interval which sends 0 to 0 and 1 to infinity. -/
def clock (s : I) : ℝ≥0∞ :=
  ENNReal.ofReal s * (ENNReal.ofReal (1 - (s : ℝ)))⁻¹

@[simp] theorem clock_zero : clock 0 = 0 := by simp [clock]
@[simp] theorem clock_one : clock 1 = ∞ := by simp [clock]

theorem continuous_clock : Continuous clock := by
  apply Continuous.ennreal_mul (ENNReal.continuous_ofReal.comp continuous_subtype_val)
    (ENNReal.continuous_ofReal.comp (continuous_const.sub continuous_subtype_val)).inv
  · intro s
    by_cases h : 0 < (s : ℝ)
    · exact Or.inl (ENNReal.ofReal_pos.mpr h).ne'
    · exact Or.inr (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr (by change 0 < 1 - (s : ℝ); linarith)).ne')
  · exact fun _ => Or.inr ENNReal.ofReal_ne_top

/-- Criterion for continuity on the compactified parameter interval. -/
theorem continuous_extend {E : Type*} [TopologicalSpace E] {f : ℝ≥0∞ → E}
    (hc : Continuous (fun t : ℝ≥0 => f t))
    (hl : Tendsto (fun t : ℝ≥0 => f t) atTop (𝓝 (f ∞))) : Continuous f := by
  apply continuous_iff_continuousAt.mpr
  intro t
  by_cases h : t = ∞
  · subst t
    intro s hs
    obtain ⟨r, hr⟩ := mem_atTop_sets.mp (hl hs)
    change f ⁻¹' s ∈ 𝓝 ∞
    filter_upwards [eventually_gt_nhds (ENNReal.coe_lt_top (r := r))] with a ha
    by_cases han : a = ∞
    · exact han.symm ▸ (show f ∞ ∈ s from mem_of_mem_nhds hs)
    · rw [← ENNReal.coe_toNNReal han] at ha
      change f a ∈ s
      rw [← ENNReal.coe_toNNReal han]
      exact hr _ (ENNReal.coe_lt_coe.mp ha).le
  · rw [← ENNReal.coe_toNNReal h]
    exact ENNReal.continuousAt_coe_iff.mpr (hc.continuousAt)

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

theorem norm_sq_toLp {f : X → H} (hf : MemLp f 2 μ) :
    ‖hf.toLp f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  have he : eLpNorm f 2 μ ^ 2 = ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ := by
    simpa using eLpNorm_nnreal_pow_eq_lintegral (p := 2) two_ne_zero hf.aestronglyMeasurable
  rw [Lp.norm_toLp, ← ENNReal.toReal_pow, he, integral_eq_lintegral_of_nonneg_ae]
  · simp_rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  · exact Eventually.of_forall fun _ => sq_nonneg _
  · exact (hf.aestronglyMeasurable.norm.aemeasurable.pow_const 2).aestronglyMeasurable

namespace Field

variable (D : Field X)

/-- Actual unit section, including the endpoint. -/
def vector (t : ℝ≥0∞) (x : X) : H :=
  if t = ∞ then D.endpoint x else D.moving t.toNNReal x

@[simp] theorem vector_top : D.vector ∞ = D.endpoint := by ext x; simp [vector]

@[simp] theorem vector_coe (t : ℝ≥0) : D.vector t = D.moving t := by
  funext x
  simp [vector]

@[simp] theorem vector_zero : D.vector 0 = D.u := by
  funext x
  simp [vector]

@[simp] theorem vector_norm (t : ℝ≥0∞) (x : X) : ‖D.vector t x‖ = 1 := by
  unfold vector
  split <;> simp

theorem continuous_vector (x : X) : Continuous (fun t => D.vector t x) := by
  apply continuous_extend
  · simp only [vector_coe]
    exact D.moving_continuous x
  · simp only [vector_coe, vector_top]
    exact D.tendsto_endpoint x

theorem measurable_vector : StronglyMeasurable (fun z : ℝ≥0∞ × X => D.vector z.1 z.2) :=
  StronglyMeasurable.piecewise
    (measurableSet_eq_fun measurable_fst measurable_const)
    (D.measurable_endpoint.comp_measurable measurable_snd)
    (D.measurable_moving measurable_snd measurable_fst.ennreal_toNNReal)

variable (μ : Measure X) [IsFiniteMeasure μ]

theorem vector_mem (t : ℝ≥0∞) : MemLp (D.vector t) 2 μ := by
  have h : StronglyMeasurable (D.vector t) :=
    D.measurable_vector.comp_measurable (measurable_const.prodMk measurable_id)
  exact MemLp.of_bound h.aestronglyMeasurable 1 (Eventually.of_forall fun x =>
    (D.vector_norm t x).le)

def sectionPath (t : ℝ≥0∞) : Lp H 2 μ := (D.vector_mem μ t).toLp _

theorem sectionPath_apply (t : ℝ≥0∞) :
    ⇑(D.sectionPath μ t) =ᵐ[μ] D.vector t := (D.vector_mem μ t).coeFn_toLp

theorem continuous_sectionPath : Continuous (D.sectionPath μ) := by
  rw [continuous_iff_continuousAt]
  intro t
  let f (s : ℝ≥0∞) (x : X) : ℝ := ‖D.vector s x - D.vector t x‖ ^ 2
  have hm (s : ℝ≥0∞) : AEStronglyMeasurable (f s) μ :=
    (((D.vector_mem μ s).sub (D.vector_mem μ t)).aestronglyMeasurable.norm.aemeasurable.pow_const
      2).aestronglyMeasurable
  have hb (s : ℝ≥0∞) (x : X) : ‖f s x‖ ≤ 4 := by
    have hu := norm_sub_le (D.vector s x) (D.vector t x)
    rw [D.vector_norm, D.vector_norm] at hu
    unfold f
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact (pow_le_pow_left₀ (norm_nonneg _) hu 2).trans_eq (by norm_num)
  have hl (x : X) : Tendsto (fun s => f s x) (𝓝 t) (𝓝 0) := by
    simpa [f] using (((D.continuous_vector x).tendsto t).sub_const (D.vector t x)).norm.pow 2
  have hi := tendsto_integral_filter_of_dominated_convergence (μ := μ)
    (F := f) (f := fun _ => (0 : ℝ)) (fun _ => 4)
    (Eventually.of_forall hm) (Eventually.of_forall fun s => Eventually.of_forall (hb s))
    (integrable_const _) (Eventually.of_forall hl)
  have he (s) : ∫ x, f s x ∂μ = ‖D.sectionPath μ s - D.sectionPath μ t‖ ^ 2 := by
    rw [sectionPath, sectionPath, ← MemLp.toLp_sub, norm_sq_toLp]
    rfl
  simp_rw [he, integral_zero] at hi
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hi.sqrt

end Field

/-- Time-domain realization of the section path, with the normalization of
the Fourier transform fixed by mathlib's Plancherel isometry. -/
def synthesis : Sections ≃ₗᵢ[ℂ] Wavelets.H :=
  fiberize.symm.trans (Lp.fourierTransformₗᵢ ℝ ℂ).symm

theorem synthesis_apply (g : Sections) :
    ∀ᵐ ξ ∂base, ∀ k : ℤ, (𝓕 (synthesis g) : Wavelets.H) (ξ + k) = g ξ k := by
  have he : (𝓕 (synthesis g) : Wavelets.H) = fiberize.symm g :=
    (Lp.fourierTransformₗᵢ ℝ ℂ).apply_symm_apply _
  rw [he]
  exact assemble_apply g

namespace Field

variable (D : Field ℝ)

def signal (s : I) : Wavelets.H := synthesis (D.sectionPath base (clock s))

theorem continuous_signal : Continuous D.signal :=
  synthesis.continuous.comp ((D.continuous_sectionPath base).comp continuous_clock)

theorem signal_apply (s : I) :
    ∀ᵐ ξ ∂base, ∀ k : ℤ, (𝓕 (D.signal s) : Wavelets.H) (ξ + k) = D.vector (clock s) ξ k := by
  filter_upwards [synthesis_apply (D.sectionPath base (clock s)), D.sectionPath_apply base (clock s)]
    with ξ h he
  intro k
  rw [← he]
  exact h k

theorem signal_start {ψ : Wavelets.H}
    (h : ∀ᵐ ξ ∂base, ∀ k : ℤ, (𝓕 ψ : Wavelets.H) (ξ + k) = D.u ξ k) :
    D.signal 0 = ψ := by
  apply (Lp.fourierTransformₗᵢ ℝ ℂ).injective
  change (𝓕 (D.signal 0) : Wavelets.H) = 𝓕 ψ
  apply Lp.ext
  apply ae_cell_iff.mpr
  filter_upwards [D.signal_apply 0, h] with ξ h₀ hψ
  rw [clock_zero, vector_zero] at h₀
  exact fun k => (h₀ k).trans (hψ k).symm

theorem signal_end :
    ∀ᵐ ξ ∂base, ∀ k : ℤ, (𝓕 (D.signal 1) : Wavelets.H) (ξ + k) =
      if D.label ξ = k then D.phase ξ else 0 := by
  have h := D.signal_apply 1
  simp_rw [clock_one, vector_top, endpoint_coord] at h
  exact h

end Field
end Wavelets.Fiber
