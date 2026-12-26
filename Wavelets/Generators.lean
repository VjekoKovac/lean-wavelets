module

public import Wavelets.Range
public import Wavelets.Duality
public import Wavelets.FiniteData

/-! # Range functions of the wavelet core and its one-scale extension -/

@[expose] public section
noncomputable section
namespace Wavelets

open MeasureTheory Submodule Filter Set Topology
open scoped FourierTransform InnerProductSpace ENNReal
open Fiber (base fiberize Sections)

theorem projection_of_parts {J : Bundle} [∀ ξ, (J ξ).HasOrthogonalProjection]
    {K : Submodule ℂ H} [K.HasOrthogonalProjection] (h₁ : K ≤ sections J)
    (h₂ : ∀ g ∈ Kᗮ, ∀ᵐ ξ ∂base, fiberize g ξ ∈ (J ξ)ᗮ) : Projects K J := by
  intro g
  have hh := h₂ _ (K.sub_starProjection_mem_orthogonal g)
  rw [map_sub] at hh
  filter_upwards [mem_sections.mp (h₁ (K.starProjection_apply_mem g)),hh,
    Lp.coeFn_sub (fiberize g) (fiberize (K.starProjection g))] with ξ h ho he
  rw [he,Pi.sub_apply] at ho
  exact (eq_starProjection_of_mem_orthogonal h ho).symm

/-- Only shift invariance and countably many generators are required here. -/
theorem generated_range (K : Submodule ℂ H) [K.HasOrthogonalProjection] (hK : SI K)
    (v : ℕ → H) (hv : (span ℂ (range v)).topologicalClosure = K) :
    Projects K (fun ξ => (span ℂ (range fun n => fiberize (v n) ξ)).topologicalClosure) := by
  apply projection_of_parts
  · rw [← hv]
    apply topologicalClosure_minimal _ _ (sections_closed _)
    apply span_le.mpr
    rintro _ ⟨n,rfl⟩
    exact mem_sections.mpr (ae_of_all _ fun ξ =>
      le_topologicalClosure _ (subset_span (mem_range_self n)))
  · intro g hg
    have hh (n) := (modulation_orthogonal (v n) g).mp (fun k =>
      inner_right_of_mem_orthogonal (hK k _ (by
        rw [← hv]; exact le_topologicalClosure _ (subset_span (mem_range_self n)))) hg)
    filter_upwards [ae_all_iff.mpr hh] with ξ h
    rw [orthogonal_closure,perp_span]
    rintro _ ⟨n,rfl⟩
    exact h n

/-- The extra direction in the positive dilation of the core. -/
def enlarged (A : Fiber.Field ℝ) : Bundle := fun ξ => A.J ξ ⊔ ℂ ∙ A.u ξ

instance enlargedFinite (A : Fiber.Field ℝ) (ξ : ℝ) : FiniteDimensional ℂ (enlarged A ξ) := by
  unfold enlarged
  infer_instance

/-- A field chosen on a common conull set for a frequency-side wavelet. -/
structure Realizes (f : H) (A : Fiber.Field ℝ) : Prop where
  proj : Projects (core f) A.J
  section_eq : ⇑(fiberize f) =ᵐ[base] A.u
  order_eq : ∀ᵐ ξ ∂base, A.σ ξ = Fiber.ordering ξ
  weights : ∀ᵐ ξ ∂base, ∀ k, (A.w ξ).a k = Fiber.symbol (ξ+k)

namespace BasisFor

variable {f : H} (hf : BasisFor f)
include hf

theorem norm_one : ∀ᵐ ξ ∂base, ‖fiberize f ξ‖ = 1 := by
  apply (modulation_onb f).mp
  have h := hf.onb.comp (fun k => ((0:ℤ), k)) (fun _ _ h => congrArg Prod.snd h)
  simpa only [Function.comp_def, system_eq, D_zero] using h

theorem core_range :
    ∃ (v : ℝ → ℕ → Fiber.H), (∀ n, StronglyMeasurable fun ξ => v ξ n) ∧
      Projects (core f) (fun ξ => (span ℂ (Set.range (v ξ))).topologicalClosure) := by
  let T := {i : ℤ × ℤ // i.1 < 0}
  have : Nonempty T := ⟨⟨(-1,0),by decide⟩⟩
  obtain ⟨e,he⟩ := exists_surjective_nat T
  let w : ℕ → H := fun n => system f (e n).val
  have hr : range w = system f '' {i | i.1 < 0} := by
    ext x
    constructor
    · rintro ⟨n,rfl⟩
      exact ⟨_,(e n).property,rfl⟩
    · rintro ⟨i,hi,rfl⟩
      obtain ⟨n,hn⟩ := he ⟨i,hi⟩
      exact ⟨n,by simp [w,hn]⟩
  exact ⟨fun ξ n => fiberize (w n) ξ, fun _ => Lp.stronglyMeasurable _,
    generated_range (core f) (hf.si 0 le_rfl) w (by rw [hr]; rfl)⟩

omit hf in
theorem extension {A : Fiber.Field ℝ} (h : Realizes f A) :
    Projects (below f 1) (enlarged A) := by
  apply projection_of_parts
  · apply topologicalClosure_minimal _ _ (sections_closed _)
    apply span_le.mpr
    rintro _ ⟨⟨j,k⟩,hj,rfl⟩
    change j < 1 at hj
    apply mem_sections.mpr
    by_cases hz : j = 0
    · subst j
      rw [system_eq, D_zero]
      filter_upwards [fiberize_M k f,h.section_eq] with ξ hx he
      rw [hx,he]
      exact (le_sup_right : ℂ ∙ A.u ξ ≤ enlarged A ξ)
        (smul_mem _ _ (mem_span_singleton_self _))
    · have h₀ : system f (j,k) ∈ core f := system_mem_below (show j < 0 by omega)
      filter_upwards [(h.proj.mem _).mp h₀] with ξ hx
      exact (le_sup_left : A.J ξ ≤ enlarged A ξ) hx
  · intro g hg
    have h₀ := (h.proj.perp _).mp (orthogonal_le (below_mono f zero_le_one) hg)
    have h₁ := (modulation_orthogonal f g).mp fun k => by
      simpa only [system_eq,D_zero] using
        (below_perp f 1 g).mp hg (0,k) (show (0:ℤ) < 1 by decide)
    filter_upwards [h₀,h₁,h.section_eq] with ξ hx hy he
    rw [enlarged, ← inf_orthogonal, mem_inf, mem_orthogonal_singleton_iff_inner_right, ← he]
    exact ⟨hx,hy⟩

end BasisFor
end Wavelets
