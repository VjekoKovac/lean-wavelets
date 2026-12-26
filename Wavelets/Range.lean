module

public import Wavelets.Core
public import Wavelets.FiniteField

/-! # Closed spaces of sections and decomposable projections

The frequency space is unitarily identified with the direct integral over
the centered unit cell. We use almost-everywhere membership to handle fields
of subspaces whose dimensions can vary without a common bound.
-/

@[expose] public section
noncomputable section
namespace Wavelets

open MeasureTheory Submodule Filter Set Topology
open scoped FourierTransform InnerProductSpace ENNReal

abbrev Bundle := ℝ → Submodule ℂ Fiber.H

open Fiber (base fiberize Sections)

/-- The closed space of all sections taking values in a given range function. -/
def sections (J : Bundle) : Submodule ℂ H where
  carrier := {g | ∀ᵐ ξ ∂base, fiberize g ξ ∈ J ξ}
  zero_mem' := by
    change ∀ᵐ ξ ∂base, fiberize 0 ξ ∈ J ξ
    rw [map_zero]
    filter_upwards [Lp.coeFn_zero Fiber.H 2 base] with ξ h
    rw [h,Pi.zero_apply]
    exact zero_mem _
  add_mem' {x y} hx hy := by
    change ∀ᵐ ξ ∂base, fiberize (x+y) ξ ∈ J ξ
    rw [map_add]
    filter_upwards [hx, hy, Lp.coeFn_add (fiberize x) (fiberize y)] with ξ h k e
    rw [e,Pi.add_apply]
    exact (J ξ).add_mem h k
  smul_mem' c x hx := by
    change ∀ᵐ ξ ∂base, fiberize (c • x) ξ ∈ J ξ
    rw [map_smul]
    filter_upwards [hx,Lp.coeFn_smul c (fiberize x)] with ξ h e
    rw [e,Pi.smul_apply]
    exact (J ξ).smul_mem _ h

theorem mem_sections {J : Bundle} {g : H} :
    g ∈ sections J ↔ ∀ᵐ ξ ∂base, fiberize g ξ ∈ J ξ := Iff.rfl

theorem sections_mono {J K : Bundle} (h : ∀ᵐ ξ ∂base, J ξ ≤ K ξ) :
    sections J ≤ sections K := by
  intro g hg
  rw [mem_sections] at hg ⊢
  filter_upwards [hg, h] with _ hx hh
  exact hh hx

theorem sections_congr {J K : Bundle} (h : J =ᵐ[base] K) :
    sections J = sections K :=
  le_antisymm (sections_mono (h.mono fun _ he => he.le))
    (sections_mono (h.mono fun _ he => he.ge))

section
variable (J : Bundle) [∀ ξ, (J ξ).HasOrthogonalProjection]

theorem sections_closed : IsClosed (sections J : Set H) := by
  apply IsSeqClosed.isClosed
  intro x g hx h
  obtain ⟨s,_,hs⟩ := (tendstoInMeasure_of_tendsto_Lp
    ((fiberize.continuous.tendsto g).comp h)).exists_seq_tendsto_ae
  have ha := ae_all_iff.mpr (fun n => mem_sections.mp (hx n))
  change g ∈ sections J
  rw [mem_sections]
  filter_upwards [ha,hs] with ξ hξ he
  have hc : IsClosed (J ξ : Set Fiber.H) := by
    rw [← orthogonal_orthogonal (J ξ)]
    exact isClosed_orthogonal _
  exact hc.mem_of_tendsto he (Eventually.of_forall fun i => hξ (s i))

instance sectionsComplete : CompleteSpace ↥(sections J) := by
  let : IsClosed (sections J : Set H) := sections_closed J
  exact IsClosed.completeSpace_coe

/-- Weak hypotheses for constructing a projection on the space of sections. -/
def Projectable : Prop :=
  ∀ y : ℝ → Fiber.H, StronglyMeasurable y →
    StronglyMeasurable (fun ξ => (J ξ).starProjection (y ξ))

omit [∀ ξ, (J ξ).HasOrthogonalProjection] in
theorem pointwise_perp {g : H} (h : ∀ᵐ ξ ∂base, fiberize g ξ ∈ (J ξ)ᗮ) :
    g ∈ (sections J)ᗮ := by
  rw [mem_orthogonal]
  intro y hy
  rw [← fiberize.inner_map_map, L2.inner_def]
  apply integral_eq_zero_of_ae
  filter_upwards [mem_sections.mp hy,h] with _ hy' hx
  exact inner_right_of_mem_orthogonal hy' hx

theorem Projectable.projects (hJ : Projectable J) : Projects (sections J) J := by
  intro g
  let z := fun ξ => (J ξ).starProjection (fiberize g ξ)
  have hz : MemLp z 2 base := (Lp.memLp (fiberize g)).of_le
    (hJ _ (Lp.stronglyMeasurable _)).aestronglyMeasurable
    (ae_of_all _ fun _ => norm_starProjection_apply_le _ _)
  let v := fiberize.symm (hz.toLp z)
  have hv : ⇑(fiberize v) =ᵐ[base] z := by
    rw [show fiberize v = hz.toLp z from fiberize.apply_symm_apply _]
    exact hz.coeFn_toLp
  have he : (sections J).starProjection g = v := by
    apply eq_starProjection_of_mem_orthogonal
    · rw [mem_sections]
      filter_upwards [hv] with ξ h
      rw [h]
      exact starProjection_apply_mem _ _
    · apply pointwise_perp
      rw [map_sub]
      filter_upwards [hv,Lp.coeFn_sub (fiberize g) (fiberize v)] with ξ h he
      rw [he,Pi.sub_apply,h]
      exact (J ξ).sub_starProjection_mem_orthogonal (fiberize g ξ)
  rw [he]
  exact hv

end

section
variable {J : Bundle} [∀ ξ, (J ξ).HasOrthogonalProjection]
variable {K : Submodule ℂ H} [K.HasOrthogonalProjection]

theorem Projects.mem (hJ : Projects K J) (g : H) :
    g ∈ K ↔ ∀ᵐ ξ ∂base, fiberize g ξ ∈ J ξ := by
  rw [← starProjection_eq_self_iff]
  constructor
  · intro h
    filter_upwards [hJ g] with ξ he
    rw [h] at he
    exact starProjection_eq_self_iff.mp he.symm
  · intro h
    apply fiberize.injective
    refine Lp.ext ?_
    filter_upwards [h,hJ g] with ξ hξ he
    rw [he,starProjection_eq_self_iff.mpr hξ]

theorem Projects.eq_sections (hJ : Projects K J) : K = sections J :=
  SetLike.ext fun g => hJ.mem g

theorem Projects.perp (hJ : Projects K J) (g : H) :
    g ∈ Kᗮ ↔ ∀ᵐ ξ ∂base, fiberize g ξ ∈ (J ξ)ᗮ := by
  rw [← starProjection_apply_eq_zero_iff]
  constructor
  · intro h
    have hz : ⇑(fiberize (K.starProjection g)) =ᵐ[base] 0 := by
      rw [h,map_zero]
      exact Lp.coeFn_zero _ _ _
    filter_upwards [hJ g,hz] with ξ he he'
    exact (starProjection_apply_eq_zero_iff _).mp (he.symm.trans he')
  · intro h
    apply fiberize.injective
    rw [map_zero]
    refine Lp.ext ?_
    filter_upwards [h,hJ g,Lp.coeFn_zero Fiber.H 2 base] with ξ hξ he hz
    rw [he,hz,(starProjection_apply_eq_zero_iff _).mpr hξ]
    rfl

theorem Projects.congr {J' : Bundle} [∀ ξ, (J' ξ).HasOrthogonalProjection]
    (hJ : Projects K J) (he : J =ᵐ[base] J') : Projects K J' := by
  intro g
  filter_upwards [he,hJ g] with ξ e h
  rw [h,Fiber.projection_congr e]

end
end Wavelets
