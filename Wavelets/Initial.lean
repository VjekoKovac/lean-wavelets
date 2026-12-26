module

public import Wavelets.Reconstruction
public import Wavelets.Dimension
public import Wavelets.Multiplier

/-! # Choosing the initial finite-dimensional flag -/

@[expose] public section
noncomputable section
namespace Wavelets

open MeasureTheory Submodule Filter Set Topology FourierTransform
open scoped FourierTransform InnerProductSpace ENNReal NNReal
open Fiber (base fiberize Sections)

theorem BasisFor.realization {f : H} (hf : BasisFor f) :
    ∃ A : Fiber.Field ℝ, Realizes f A := by
  obtain ⟨v,hv,hp⟩ := hf.core_range
  let J : Bundle := fun ξ => (span ℂ (range (v ξ))).topologicalClosure
  have hh : Projects (core f) J := hp
  have hd := projection_dimension hf J hh
  have h₀ : f ∈ (core f)ᗮ := by
    simpa only [system_eq, M_zero, D_zero] using
      hf.high_perp (i := (0,0)) (show (0:ℤ) ≤ 0 from le_rfl)
  have he : ∀ᵐ ξ ∂base, FiniteDimensional ℂ (J ξ) ∧ span ℂ (range (v ξ)) = J ξ ∧
      ‖fiberize f ξ‖ = 1 ∧ fiberize f ξ ∈ (J ξ)ᗮ := by
    filter_upwards [hd,hf.norm_one,(hh.perp _).mp h₀] with ξ hfin hu ho
    let : FiniteDimensional ℂ (J ξ) := hfin.1
    let : FiniteDimensional ℂ (span ℂ (range (v ξ))) :=
      FiniteDimensional.of_injective
        (inclusion (show span ℂ (range (v ξ)) ≤ J ξ from le_topologicalClosure _))
        (Submodule.inclusion_injective _)
    exact ⟨hfin.1,(topologicalClosure_eq_self _).symm,hu,ho⟩
  obtain ⟨A,hA⟩ := Fiber.Field.of_ae hv (Lp.stronglyMeasurable _) he
  exact ⟨A,hh.congr (hA.mono fun _ h => h.1.symm),hA.mono fun _ h => h.2.1.symm,
    hA.mono fun _ h => h.2.2.1,hA.mono fun _ h => h.2.2.2⟩

/-- The mask relating the dilated and undilated multipliers cancels on
orthogonal complements. This is the dual form of the closure identity in §4. -/
theorem Realizes.finite_step {f : H} {A : Fiber.Field ℝ} (h : Realizes f A)
    (t : ℝ≥0) (g : H) :
    (∀ᵐ ξ ∂base, fiberize (D 1 g) ξ ∈ ((A.w ξ).deform (enlarged A ξ) t)ᗮ) ↔
      (∀ᵐ ξ ∂base, fiberize g ξ ∈ ((A.w ξ).deform (A.J ξ) t)ᗮ) := by
  apply sinc_dilate A h.weights
  intro y
  rw [← (BasisFor.extension h).perp,← h.proj.perp,D_perp_core]

/-- Passing from rank equality on one period to equality on the whole line. -/
theorem equal_dimension {ψ φ : H} (hψ : ψ ∈ W) (hφ : φ ∈ W)
    (J K : Bundle) [∀ ξ, (J ξ).HasOrthogonalProjection] [∀ ξ, (K ξ).HasOrthogonalProjection]
    (hp : Projects (core (𝓕 ψ)) J) (hq : Projects (core (𝓕 φ)) K)
    (he : ∀ ξ, Module.finrank ℂ (J ξ) = Module.finrank ℂ (K ξ)) :
    dimension ψ =ᵐ[volume] dimension φ := by
  have h₁ := projection_dimension ((mem_W_iff _).mp hψ) J hp
  have h₂ := projection_dimension ((mem_W_iff _).mp hφ) K hq
  rw [fourierInv_fourier_eq] at h₁ h₂
  apply Fiber.ae_cell_iff.mpr
  filter_upwards [h₁,h₂] with ξ e₁ e₂
  intro k
  rw [dimension_period,dimension_period,← e₁.2,← e₂.2,he]

end Wavelets
