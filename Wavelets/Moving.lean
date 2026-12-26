module

public import Wavelets.Generators
public import Wavelets.FiniteDensity

/-!
# Moving a core and its one-dimensional extension

The weights act simultaneously on the two nested spaces. At finite times
orthogonalization gives the extra direction. At infinity it is exactly the
coordinate whose pivot appears when the initial detail is adjoined.
-/

@[expose] public section

noncomputable section
namespace Wavelets

open Submodule Filter Topology
open scoped ENNReal NNReal InnerProductSpace

/-- Fiberwise deformation including the limiting coordinate space. -/
def move (A : Fiber.Field ℝ) (J : Bundle) (t : ℝ≥0∞) : Bundle := fun ξ =>
  if t = ∞ then Fiber.terminal (A.σ ξ) (J ξ) else (A.w ξ).deform (J ξ) t.toNNReal

@[simp] theorem move_coe (A : Fiber.Field ℝ) (J : Bundle) (t : ℝ≥0) (ξ : ℝ) :
    move A J t ξ = (A.w ξ).deform (J ξ) t := by simp [move]

@[simp] theorem move_top (A : Fiber.Field ℝ) (J : Bundle) (ξ : ℝ) :
    move A J ∞ ξ = Fiber.terminal (A.σ ξ) (J ξ) := by simp [move]

@[simp] theorem move_zero (A : Fiber.Field ℝ) (J : Bundle) : move A J 0 = J := by
  funext ξ
  simp [move]

instance moveFinite (A : Fiber.Field ℝ) (J : Bundle) [∀ ξ, FiniteDimensional ℂ (J ξ)]
    (t : ℝ≥0∞) (ξ : ℝ) : FiniteDimensional ℂ (move A J t ξ) := by
  induction t using ENNReal.recTopCoe with
  | top => rw [move_top]; infer_instance
  | coe r => rw [move_coe]; infer_instance

theorem move_rank (A : Fiber.Field ℝ) (t : ℝ≥0∞) (ξ : ℝ) :
    Module.finrank ℂ (move A A.J t ξ) = Module.finrank ℂ (A.J ξ) := by
  induction t using ENNReal.recTopCoe with
  | top => rw [move_top, Fiber.finrank_terminal]
  | coe r => rw [move_coe, Fiber.Weights.finrank_deform]

theorem move_match (A : Fiber.Field ℝ) (t : ℝ≥0∞) {ξ : ℝ} (h : A.σ ξ 0 = 0) :
    ∀ v ∈ A.J ξ, ∃ z ∈ move A A.J t ξ, z 0 = v 0 ∧ ‖z‖ ≤ ‖v‖ := by
  induction t using ENNReal.recTopCoe with
  | top => rw [move_top]; exact Fiber.terminal_match h _
  | coe r => rw [move_coe]; exact (A.w ξ).deform_match h _ _

namespace Fiber

theorem terminal_detail {σ : ℕ ≃ ℤ} {J K : Submodule ℂ H} {p : ℕ} {ω : ℂ}
    (h : J ≤ K) (hp : pivots σ K \ pivots σ J = {p}) (hω : ‖ω‖ = 1) :
    ω • axis (σ p) ∈ (terminal σ J)ᗮ ∧
      terminal σ K = terminal σ J ⊔ ℂ ∙ (ω • axis (σ p)) := by
  have he : p ∈ pivots σ K \ pivots σ J := hp.symm ▸ Set.mem_singleton p
  have hn : ω ≠ 0 := norm_ne_zero_iff.mp (by rw [hω]; exact one_ne_zero)
  rw [span_singleton_smul_eq (isUnit_iff_ne_zero.mpr hn)]
  refine ⟨smul_mem _ _ (axis_orthogonal σ J he.2), le_antisymm ?_
    (sup_le (terminal_mono σ h)
      ((span_singleton_le_iff_mem _ _).mpr ((axis_mem_iff _ _ _).mpr he.1)))⟩
  apply span_le.mpr
  rintro _ ⟨q,rfl⟩
  by_cases hq : (q : ℕ) ∈ pivots σ J
  · exact mem_sup_left ((axis_mem_iff _ _ _).mpr hq)
  · have hq' : (q : ℕ) ∈ pivots σ K \ pivots σ J := ⟨q.property,hq⟩
    rw [hp, Set.mem_singleton_iff] at hq'
    change axis (σ q) ∈ (terminal σ J ⊔ ℂ ∙ axis (σ p) : Submodule ℂ H)
    rw [hq']
    exact mem_sup_right (mem_span_singleton_self _)

theorem Weights.finite_detail {σ : ℕ ≃ ℤ} (w : Weights σ)
    (J : Submodule ℂ H) [FiniteDimensional ℂ J] {u : H} (hu : u ∉ J) (t : ℝ≥0) :
    w.unitSection J u t ∈ (w.deform J t)ᗮ ∧
      w.deform (J ⊔ ℂ ∙ u) t = w.deform J t ⊔ ℂ ∙ w.unitSection J u t := by
  constructor
  · exact smul_mem _ _ (sub_starProjection_mem_orthogonal _)
  · rw [unitSection, span_direction (w.residual_nonzero J hu t)]
    have he : w.deform (J ⊔ ℂ ∙ u) t = w.deform J t ⊔ ℂ ∙ w.flow t u := by
      rw [deform, Submodule.map_sup, Submodule.map_span, Set.image_singleton, deform]
    rw [he, sup_residual]
    rfl

end Fiber

theorem move_detail (A : Fiber.Field ℝ) (t : ℝ≥0∞) (ξ : ℝ) :
    A.vector t ξ ∈ (move A A.J t ξ)ᗮ ∧
      move A (enlarged A) t ξ = move A A.J t ξ ⊔ ℂ ∙ A.vector t ξ := by
  induction t using ENNReal.recTopCoe with
  | top =>
    obtain ⟨p,ω,hp,hω,hl⟩ := (A.w ξ).section_limit (A.J ξ) (A.outside ξ)
    have he := tendsto_nhds_unique (A.tendsto_endpoint ξ) hl
    rw [A.vector_top, he, move_top, move_top]
    exact Fiber.terminal_detail le_sup_left hp hω
  | coe r =>
    rw [A.vector_coe, move_coe, move_coe]
    exact (A.w ξ).finite_detail (A.J ξ) (A.outside ξ) r

end Wavelets
