module

public import Wavelets.FiniteIsometry
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-!
# Measurable fields of finite-dimensional subspaces and unit sections

A countable family of strongly measurable generating sections suffices.
We do not choose a basis measurably. Instead, project on successively
larger finite families by rank-one updates, also valid for dependent
columns. The projections converge strongly by mathlib's result for a
monotone sequence of subspaces.
-/

@[expose] public section

noncomputable section
namespace Wavelets.Fiber

open Filter Topology MeasureTheory Submodule
open scoped ENNReal NNReal lp InnerProductSpace

variable {X : Type*} [MeasurableSpace X]

def prefixSpan (v : ℕ → H) (n : ℕ) := span ℂ (v '' (Finset.range n : Set ℕ))

instance finite_prefix (v : ℕ → H) (n : ℕ) : FiniteDimensional ℂ (prefixSpan v n) :=
  FiniteDimensional.span_of_finite ℂ ((Finset.range n).finite_toSet.image v)

theorem prefix_succ (v : ℕ → H) (n : ℕ) :
    prefixSpan v (n+1) = prefixSpan v n ⊔ ℂ ∙ v n := by
  rw [prefixSpan, Finset.range_add_one, Finset.coe_insert, Set.image_insert_eq, span_insert,
    sup_comm, prefixSpan]

theorem prefix_mono (v : ℕ → H) : Monotone (prefixSpan v) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [prefix_succ]
  exact le_sup_left

theorem prefix_iSup (v : ℕ → H) : ⨆ n, prefixSpan v n = span ℂ (Set.range v) := by
  apply le_antisymm
  · exact iSup_le fun n => span_mono (Set.image_subset_range _ _)
  · apply span_le.mpr
    rintro _ ⟨n,rfl⟩
    exact (le_iSup (prefixSpan v) (n+1)) (subset_span ⟨n, Finset.mem_range.mpr (by omega), rfl⟩)

theorem stronglyMeasurable_projected_line {x y : X → H} (hx : StronglyMeasurable x)
    (hy : StronglyMeasurable y) : StronglyMeasurable fun i => (ℂ ∙ x i).starProjection (y i) := by
  simp_rw [starProjection_singleton, RCLike.ofReal_eq_complex_ofReal]
  exact ((hx.inner (𝕜 := ℂ) hy).measurable.div
    (hx.norm.measurable.pow_const 2).complex_ofReal).stronglyMeasurable.smul hx

theorem stronglyMeasurable_prefix {v : X → ℕ → H}
    (hv : ∀ n, StronglyMeasurable fun i => v i n) (n : ℕ) {y : X → H}
    (hy : StronglyMeasurable y) :
    StronglyMeasurable fun i => (prefixSpan (v i) n).starProjection (y i) := by
  induction n generalizing y with
  | zero =>
    have he (i : X) : (prefixSpan (v i) 0).starProjection = 0 :=
      (projection_congr (K := ⊥) (by simp [prefixSpan])).trans starProjection_bot
    simp_rw [he, zero_apply]
    exact stronglyMeasurable_const
  | succ n ih =>
    simp_rw [fun i => projection_congr (prefix_succ (v i) n), projection_update, add_apply]
    exact (ih hy).add (stronglyMeasurable_projected_line ((hv n).sub (ih (hv n))) hy)

/-- Measurability of a projection field acting on any measurable section. -/
theorem stronglyMeasurable_project {J : X → Submodule ℂ H} [∀ i, FiniteDimensional ℂ (J i)]
    {v : X → ℕ → H} (hv : ∀ n, StronglyMeasurable fun i => v i n)
    (hJ : ∀ i, span ℂ (Set.range (v i)) = J i) {y : X → H}
    (hy : StronglyMeasurable y) :
    StronglyMeasurable fun i => (J i).starProjection (y i) := by
  apply stronglyMeasurable_of_tendsto atTop (fun n => stronglyMeasurable_prefix hv n hy)
  rw [tendsto_pi_nhds]
  intro i
  have he : (⨆ n, prefixSpan (v i) n).topologicalClosure = J i := by
    rw [prefix_iSup, hJ, Submodule.topologicalClosure_eq_self]
  rw [← projection_congr he]
  exact starProjection_tendsto_closure_iSup _ (prefix_mono (v i)) _

/-- Fiber data on a common good set of parameters, or extended as needed off
that set. All measurability assumptions concern the starting field and the
weights. In particular there is no assumption on a deformed projection. -/
structure Field (X : Type*) [MeasurableSpace X] where
  σ : X → ℕ ≃ ℤ
  w : ∀ i, Weights (σ i)
  weights : ∀ k, Measurable fun i => (w i).a k
  J : X → Submodule ℂ H
  finite : ∀ i, FiniteDimensional ℂ (J i)
  v : X → ℕ → H
  generators : ∀ n, StronglyMeasurable fun i => v i n
  generates : ∀ i, span ℂ (Set.range (v i)) = J i
  u : X → H
  measurable : StronglyMeasurable u
  unit : ∀ i, ‖u i‖ = 1
  detail : ∀ i, u i ∈ (J i)ᗮ

namespace Field

attribute [instance] finite

variable (D : Field X)

theorem outside (i : X) : D.u i ∉ D.J i := by
  intro hm
  have he := Submodule.disjoint_def.mp (D.J i).orthogonal_disjoint _ hm (D.detail i)
  simpa [he] using D.unit i

variable {Y : Type*} [MeasurableSpace Y] {i : Y → X} {t : Y → ℝ≥0}

theorem measurable_flow (hi : Measurable i) (ht : Measurable t) {y : Y → H}
    (hy : StronglyMeasurable y) :
    StronglyMeasurable fun z => (D.w (i z)).flow (t z) (y z) := by
  apply stronglyMeasurable_of_coordinates
  intro k
  exact (((D.weights k).comp hi).pow (NNReal.continuous_coe.measurable.comp ht)).complex_ofReal.mul
    (measurable_coordinate hy k)

theorem measurable_projection (hi : Measurable i) (ht : Measurable t) {y : Y → H}
    (hy : StronglyMeasurable y) :
    StronglyMeasurable fun z => ((D.w (i z)).deform (D.J (i z)) (t z)).starProjection (y z) := by
  apply stronglyMeasurable_project
    (v := fun z => (D.w (i z)).flow (t z) ∘ D.v (i z))
    (fun n => D.measurable_flow hi ht ((D.generators n).comp_measurable hi)) _ hy
  intro z
  rw [Set.range_comp, span_image, D.generates]
  rfl

/-- The normalized sections at finite times. -/
def moving (t : ℝ≥0) (i : X) : H := (D.w i).unitSection (D.J i) (D.u i) t

theorem measurable_moving (hi : Measurable i) (ht : Measurable t) :
    StronglyMeasurable fun z => D.moving (t z) (i z) := by
  have hm := D.measurable_flow hi ht (D.measurable.comp_measurable hi)
  have hr := hm.sub (D.measurable_projection hi ht hm)
  exact hr.norm.measurable.complex_ofReal.inv.stronglyMeasurable.smul hr

@[simp] theorem moving_zero (i : X) : D.moving 0 i = D.u i :=
  (D.w i).unitSection_zero (D.J i) (D.detail i) (D.unit i)

@[simp] theorem moving_norm (t : ℝ≥0) (i : X) : ‖D.moving t i‖ = 1 :=
  (D.w i).unitSection_norm (D.J i) (D.outside i) t

theorem moving_continuous (i : X) : Continuous (fun t => D.moving t i) :=
  (D.w i).continuous_section (D.J i) (D.outside i)

theorem limiting_axis (i : X) :
    ∃ (k : ℤ) (ω : ℂ), ‖ω‖ = 1 ∧ Tendsto (fun t => D.moving t i) atTop (𝓝 (ω • axis k)) := by
  obtain ⟨p,ω,_,hω,hl⟩ := (D.w i).section_limit (D.J i) (D.outside i)
  exact ⟨D.σ i p,ω,hω,hl⟩

def label (i : X) : ℤ := (D.limiting_axis i).choose
def phase (i : X) : ℂ := (D.limiting_axis i).choose_spec.choose
def endpoint (i : X) : H := D.phase i • axis (D.label i)

@[simp] theorem phase_norm (i : X) : ‖D.phase i‖ = 1 :=
  (D.limiting_axis i).choose_spec.choose_spec.1

@[simp] theorem endpoint_norm (i : X) : ‖D.endpoint i‖ = 1 := by
  simp [endpoint, norm_smul]

theorem tendsto_endpoint (i : X) :
    Tendsto (fun t => D.moving t i) atTop (𝓝 (D.endpoint i)) :=
  (D.limiting_axis i).choose_spec.choose_spec.2

theorem measurable_endpoint : StronglyMeasurable D.endpoint := by
  apply stronglyMeasurable_of_tendsto (atTop : Filter ℝ≥0) (f := D.moving)
    (fun t => D.measurable_moving measurable_id measurable_const)
  exact tendsto_pi_nhds.mpr D.tendsto_endpoint

theorem endpoint_coord (i : X) (k : ℤ) :
    D.endpoint i k = if D.label i = k then D.phase i else 0 := by
  unfold endpoint
  rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  by_cases h : D.label i = k
  · subst k
    simp
  · simp [h, axis_other (Ne.symm h)]

theorem measurable_label : Measurable D.label := by
  apply measurable_to_countable'
  intro k
  have he : D.label ⁻¹' {k} = {i | ‖D.endpoint i k‖ = 1} := by
    ext i
    by_cases h : D.label i = k <;> simp [h, endpoint_coord]
  rw [he]
  exact measurableSet_eq_fun (measurable_coordinate D.measurable_endpoint k).norm measurable_const

theorem measurable_phase : Measurable D.phase := by
  have hm : Measurable (fun z : X × ℤ => D.endpoint z.1 z.2) :=
    measurable_from_prod_countable_left (measurable_coordinate D.measurable_endpoint)
  have he := hm.comp (measurable_id.prodMk D.measurable_label)
  simpa [Function.comp_def, endpoint_coord] using he

end Field
end Wavelets.Fiber
