module

public import Wavelets.Range
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # The doubling relation at the limiting parameter

Projective convergence on almost every fiber implies convergence of projection
norms for each fixed input by dominated convergence. At every finite stage
the unitary dilation intertwines the two global projections. Equality of
their norms therefore survives passage to the limit.
-/

@[expose] public section

noncomputable section

open MeasureTheory Submodule Filter Topology
open scoped ENNReal InnerProductSpace

namespace Wavelets

open Fiber (base fiberize)

/-- The change of scale intertwines projections whenever it carries the
orthogonal complements onto one another. -/
theorem projection_D {J F : Submodule ℂ H} [J.HasOrthogonalProjection]
    [F.HasOrthogonalProjection] (h : ∀ g, D 1 g ∈ Fᗮ ↔ g ∈ Jᗮ) (g : H) :
    F.starProjection (D 1 g) = D 1 (J.starProjection g) := by
  apply eq_starProjection_of_mem_orthogonal
  · rw [← orthogonal_orthogonal F, mem_orthogonal]
    intro y hy
    have hu : D (-1) y ∈ Jᗮ := (h _).mp (by rwa [← D_add, add_neg_cancel, D_zero])
    rw [← neg_neg (1 : ℤ), ← adj_D]
    exact inner_left_of_mem_orthogonal (J.starProjection_apply_mem _) hu
  · rw [← map_sub, h]
    exact J.sub_starProjection_mem_orthogonal _

theorem projection_norm_integral {J : Bundle} [∀ ξ, (J ξ).HasOrthogonalProjection]
    (hJ : Projectable J) (g : H) :
    ‖(sections J).starProjection g‖ ^ 2 =
      ∫ ξ, ‖(J ξ).starProjection (fiberize g ξ)‖ ^ 2 ∂base := by
  rw [← fiberize.norm_map ((sections J).starProjection g), ← real_inner_self_eq_norm_sq,
    L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Projectable.projects J hJ g] with ξ h
  rw [h, real_inner_self_eq_norm_sq]

/-- Dominated convergence with the squared fiber norm as majorant. -/
theorem projection_norm_limit (J : ℕ → Bundle) (J' : Bundle)
    [∀ n ξ, (J n ξ).HasOrthogonalProjection] [∀ ξ, (J' ξ).HasOrthogonalProjection]
    (hJ : ∀ n, Projectable (J n)) (hJ' : Projectable J')
    (hj : ∀ᵐ ξ ∂base, Tendsto (fun n => (J n ξ).starProjection) atTop (𝓝 (J' ξ).starProjection))
    (g : H) : Tendsto (fun n => ‖(sections (J n)).starProjection g‖ ^ 2) atTop
      (𝓝 (‖(sections J').starProjection g‖ ^ 2)) := by
  simp only [projection_norm_integral (hJ _) g, projection_norm_integral hJ' g]
  have hi := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable (fiberize g))).mp
    (Lp.memLp (fiberize g))
  refine tendsto_integral_of_dominated_convergence _ (fun n =>
    ((hJ n _ (Lp.stronglyMeasurable (fiberize g))).norm.measurable.pow_const 2).aestronglyMeasurable)
    hi (fun n => ae_of_all _ fun ξ => ?_) ?_
  · rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_starProjection_apply_le _ _) 2
  · filter_upwards [hj] with ξ h
    exact (Fiber.tendsto_apply h tendsto_const_nhds).norm.pow 2

theorem dilation_limit (J F : ℕ → Bundle) (J' F' : Bundle)
    [∀ n ξ, (J n ξ).HasOrthogonalProjection] [∀ n ξ, (F n ξ).HasOrthogonalProjection]
    [∀ ξ, (J' ξ).HasOrthogonalProjection] [∀ ξ, (F' ξ).HasOrthogonalProjection]
    (hJ : ∀ n, Projectable (J n)) (hF : ∀ n, Projectable (F n))
    (hJ' : Projectable J') (hF' : Projectable F')
    (hj : ∀ ξ, Tendsto (fun n => (J n ξ).starProjection) atTop (𝓝 (J' ξ).starProjection))
    (hf : ∀ ξ, Tendsto (fun n => (F n ξ).starProjection) atTop (𝓝 (F' ξ).starProjection))
    (h : ∀ n g, D 1 g ∈ (sections (F n))ᗮ ↔ g ∈ (sections (J n))ᗮ)
    (g : H) : D 1 g ∈ (sections F')ᗮ ↔ g ∈ (sections J')ᗮ := by
  have ht := projection_norm_limit F F' hF hF' (ae_of_all _ hf) (D 1 g)
  have ht' := projection_norm_limit J J' hJ hJ' (ae_of_all _ hj) g
  simp only [projection_D (h _) g, LinearIsometry.norm_map] at ht
  have he := tendsto_nhds_unique ht ht'
  have he' := congrArg (fun x : ℝ => x = 0) he
  simpa only [sq_eq_zero_iff, norm_eq_zero, starProjection_apply_eq_zero_iff, eq_iff_iff] using he'

end Wavelets
