module

public import Wavelets.CoreDefs
public import Wavelets.FiniteIsometry

/-! # Range functions for closed frequency subspaces -/
@[expose] public section
noncomputable section
namespace Wavelets

open MeasureTheory Submodule Filter Set Fiber
open scoped FourierTransform InnerProductSpace ENNReal

/-- Fiberwise action of an orthogonal projection. -/
def Projects (K : Submodule ℂ Wavelets.H) [K.HasOrthogonalProjection]
    (J : ℝ → Submodule ℂ Fiber.H) [∀ ξ, (J ξ).HasOrthogonalProjection] : Prop :=
  ∀ g, ∀ᵐ ξ ∂Fiber.base, Fiber.fiberize (K.starProjection g) ξ =
    (J ξ).starProjection (Fiber.fiberize g ξ)

/-- Diagonal of the orthogonal projection on a single fiber. -/
def diag (J : Submodule ℂ Fiber.H) [J.HasOrthogonalProjection] (k : ℤ) : ℝ≥0∞ :=
  ‖J.starProjection (Fiber.axis k)‖ₑ ^ 2

instance belowComplete (f : Wavelets.H) (n : ℤ) : CompleteSpace ↥(below f n) := by
  let : IsClosed (below f n : Set Wavelets.H) := isClosed_topologicalClosure _
  exact IsClosed.completeSpace_coe

end Wavelets
