module

public import Wavelets.FiniteFlow

/-!
# Finite-dimensional subspaces under the diagonal flow

Part (i) of the diagonal deformation lemma in Section 3 of *Wavelets
Connectivity Problem*. The endpoint is a coordinate space, even when
the initial vectors have infinitely many nonzero entries. The projector
converges in operator norm.
-/

@[expose] public section

noncomputable section
namespace Wavelets.Fiber

open Filter Topology Submodule Module
open scoped NNReal lp InnerProductSpace

variable (σ : ℕ ≃ ℤ) (J : Submodule ℂ H)

/-- The coordinate space at infinite time. -/
def terminal : Submodule ℂ H :=
  span ℂ (Set.range fun p : pivots σ J => axis (σ p))

theorem terminal_mono {J K : Submodule ℂ H} (h : J ≤ K) :
    terminal σ J ≤ terminal σ K := by
  apply span_mono
  rintro _ ⟨p, rfl⟩
  exact ⟨⟨p, pivots_mono σ h p.property⟩, rfl⟩

theorem axis_orthogonal {p : ℕ} (h : p ∉ pivots σ J) : axis (σ p) ∈ (terminal σ J)ᗮ := by
  have he : terminal σ J ≤ (ℂ ∙ axis (σ p))ᗮ := by
    apply span_le.mpr
    rintro _ ⟨q, rfl⟩
    have hne : (q : ℕ) ≠ p := fun he => h (he ▸ q.property)
    apply mem_orthogonal_singleton_iff_inner_left.mpr
    change inner ℂ _ (lp.single 2 (σ p) 1 : H) = 0
    rw [lp.inner_single_right, axis_other (σ.injective.ne hne.symm), inner_zero_left]
  exact orthogonal_le he
    (le_orthogonal_orthogonal _ (mem_span_singleton_self _))

theorem axis_mem_iff (p : ℕ) : axis (σ p) ∈ terminal σ J ↔ p ∈ pivots σ J := by
  constructor
  · intro hm
    by_contra hp
    have he := Submodule.disjoint_def.mp (terminal σ J).orthogonal_disjoint _
      hm (axis_orthogonal σ J hp)
    simpa [he] using norm_axis (σ p)
  · intro hp
    exact subset_span ⟨⟨p,hp⟩, rfl⟩

theorem first_axis_iff :
    axis (σ 0) ∈ terminal σ J ↔ ∃ x ∈ J, x (σ 0) ≠ 0 := by
  rw [axis_mem_iff]
  simp [pivots]

variable [FiniteDimensional ℂ J]

instance finite_terminal : FiniteDimensional ℂ (terminal σ J) := by
  have : Finite (pivots σ J) := Set.finite_coe_iff.mpr (finite_pivots σ J)
  exact FiniteDimensional.span_of_finite ℂ (Set.finite_range _)

theorem finrank_terminal : finrank ℂ (terminal σ J) = finrank ℂ J := by
  let := (finite_pivots σ J).fintype
  unfold terminal
  rw [finrank_span_eq_card
    (triangular_independent σ (fun p : pivots σ J => axis (σ p))
      (fun p => axis_triangular σ p)), Set.fintypeCard_eq_ncard, ncard_pivots]

namespace Weights

variable {σ} (w : Weights σ)

/-- Fiber subspace at finite time. -/
def deform (t : ℝ≥0) : Submodule ℂ H := J.map (w.flow t)

instance finite_deform (t : ℝ≥0) : FiniteDimensional ℂ (w.deform J t) := by
  unfold deform
  infer_instance

omit [FiniteDimensional ℂ J] in
@[simp] theorem deform_zero : w.deform J 0 = J := by simp [deform]

theorem deform_mono {J K : Submodule ℂ H} (h : J ≤ K) (t : ℝ≥0) :
    w.deform J t ≤ w.deform K t := Submodule.map_mono h

omit [FiniteDimensional ℂ J] in
theorem finrank_deform (t : ℝ≥0) : finrank ℂ (w.deform J t) = finrank ℂ J :=
  (Submodule.equivMapOfInjective _ (w.flow_injective t) J).finrank_eq.symm

def basisAt (t : ℝ≥0) (p : pivots σ J) : H := w.scaled p (column σ J p) t

omit [FiniteDimensional ℂ J] in
theorem basisAt_independent (t : ℝ≥0) : LinearIndependent ℂ (w.basisAt J t) :=
  triangular_independent σ (w.basisAt J t) (fun p =>
    w.scaled_triangular (column_triangular σ J p) t)

theorem basisAt_span (t : ℝ≥0) :
    span ℂ (Set.range (w.basisAt J t)) = w.deform J t := by
  let := (finite_pivots σ J).fintype
  apply Submodule.eq_of_le_of_finrank_eq
  · apply span_le.mpr
    rintro _ ⟨p, rfl⟩
    exact (w.deform J t).smul_mem _ (mem_map.mpr ⟨_, column_mem σ J p, rfl⟩)
  · rw [finrank_deform, finrank_span_eq_card (w.basisAt_independent J t),
      Set.fintypeCard_eq_ncard, ncard_pivots]

/-- Continuity at every finite time, including zero. -/
theorem continuous_projection :
    Continuous (fun t => (w.deform J t).starProjection) := by
  have : Finite (pivots σ J) := Set.finite_coe_iff.mpr (finite_pivots σ J)
  rw [continuous_iff_continuousAt]
  intro t
  exact tendsto_projection (f := w.basisAt J) (fun p : pivots σ J => (w.continuous_scaled p (column σ J p)).tendsto t)
    (w.basisAt_independent J t) (w.basisAt_span J) (w.basisAt_span J t)

/-- Norm convergence at the infinite endpoint. -/
theorem projection_limit :
    Tendsto (fun t => (w.deform J t).starProjection) atTop (𝓝 (terminal σ J).starProjection) := by
  have : Finite (pivots σ J) := Set.finite_coe_iff.mpr (finite_pivots σ J)
  exact tendsto_projection (f := w.basisAt J)
    (v := fun p : pivots σ J => axis (σ p))
    (fun p => w.scaled_tendsto (column_triangular σ J p))
    (triangular_independent σ _ (fun p => axis_triangular σ p)) (w.basisAt_span J) rfl

end Weights
end Wavelets.Fiber
