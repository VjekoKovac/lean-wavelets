module

public import Wavelets.FiniteDiagonal

/-!
# The unit vector in the one-dimensional difference of two moving fibers

Part (ii) of the diagonal deformation lemma in Section 3 of *Wavelets
Connectivity Problem*. The norm limit includes the phase of the actual
vector. Convergence of the moving one-dimensional subspace alone would
not determine it.
-/

@[expose] public section

noncomputable section
namespace Wavelets.Fiber

open Filter Topology Submodule Module
open scoped NNReal lp InnerProductSpace

/-- Normalization, using a complex scalar so it also acts in complex submodules. -/
def direction (x : H) : H := (‖x‖ : ℂ)⁻¹ • x

theorem norm_direction {x : H} (hx : x ≠ 0) : ‖direction x‖ = 1 := by
  rw [direction, norm_smul, norm_inv, Complex.norm_of_nonneg (norm_nonneg _),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]

theorem tendsto_direction {α : Type*} {l : Filter α} {x : α → H} {y : H}
    (h : Tendsto x l (𝓝 y)) (hy : y ≠ 0) :
    Tendsto (fun t => direction (x t)) l (𝓝 (direction y)) :=
  (h.norm.ofReal.inv₀ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hy))).smul h

theorem direction_smul_pos {r : ℝ} (hr : 0 < r) (x : H) :
    direction ((r : ℂ) • x) = direction x := by
  rw [direction, norm_smul, Complex.norm_of_nonneg hr.le, Complex.ofReal_mul,
    mul_inv_rev, mul_smul, inv_smul_smul₀ (Complex.ofReal_ne_zero.mpr hr.ne'), direction]

theorem span_direction {x : H} (hx : x ≠ 0) : ℂ ∙ direction x = ℂ ∙ x :=
  span_singleton_smul_eq (isUnit_iff_ne_zero.mpr
    (inv_ne_zero (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hx)))) _

theorem residual_span (J : Submodule ℂ H) [FiniteDimensional ℂ J] (x : H) :
    (J ⊔ ℂ ∙ x) ⊓ Jᗮ = ℂ ∙ (x - J.starProjection x) := by
  have h : ℂ ∙ (x - J.starProjection x) ≤ Jᗮ :=
    (span_singleton_le_iff_mem _ _).mpr (sub_starProjection_mem_orthogonal _)
  rw [sup_residual J x, inf_comm, ← inf_sup_assoc_of_le J h, inf_comm,
    inf_orthogonal_eq_bot, bot_sup_eq]

variable {σ : ℕ ≃ ℤ} (J : Submodule ℂ H) {u : H} {p : ℕ}

/-- A column at the new pivot represents a nonzero multiple of `u` modulo `J`. -/
theorem extra_representative (hp : p ∈ pivots σ (J ⊔ ℂ ∙ u) \ pivots σ J) :
    ∃ (v : H) (c : ℂ), v ∈ J ∧ c ≠ 0 ∧ Triangular σ p (v + c • u) := by
  obtain ⟨x, hx, ht⟩ := exists_column σ (J ⊔ ℂ ∙ u) ⟨p,hp.1⟩
  have hn : x ∉ J := fun h => hp.2 ⟨x,h,ne_of_eq_of_ne ht.1 one_ne_zero,ht.2⟩
  obtain ⟨v,hv,y,hy,he⟩ := Submodule.mem_sup.mp hx
  obtain ⟨c,rfl⟩ := mem_span_singleton.mp hy
  refine ⟨v, c, hv, ?_, he.symm ▸ ht⟩
  intro hc
  rw [hc, zero_smul, add_zero] at he
  exact hn (he ▸ hv)

namespace Weights

variable (w : Weights σ) [FiniteDimensional ℂ J]

/-- The unnormalized orthogonal residual. -/
def residual (u : H) (t : ℝ≥0) : H :=
  w.flow t u - (w.deform J t).starProjection (w.flow t u)

/-- The section in the paper, at finite parameters. -/
def unitSection (u : H) (t : ℝ≥0) : H := direction (w.residual J u t)

theorem residual_nonzero (hu : u ∉ J) (t : ℝ≥0) : w.residual J u t ≠ 0 := by
  apply residual_ne_zero
  intro h
  obtain ⟨x,hx,he⟩ := mem_map.mp h
  exact hu ((w.flow_injective t he) ▸ hx)

theorem unitSection_norm (hu : u ∉ J) (t : ℝ≥0) : ‖w.unitSection J u t‖ = 1 :=
  norm_direction (w.residual_nonzero J hu t)

theorem unitSection_span (hu : u ∉ J) (t : ℝ≥0) :
    w.deform (J ⊔ ℂ ∙ u) t ⊓ (w.deform J t)ᗮ = ℂ ∙ w.unitSection J u t := by
  have hd : w.deform (J ⊔ ℂ ∙ u) t = w.deform J t ⊔ ℂ ∙ w.flow t u := by
    rw [deform, Submodule.map_sup, Submodule.map_span, Set.image_singleton, deform]
  rw [hd, residual_span, unitSection, span_direction (w.residual_nonzero J hu t)]
  rfl

theorem unitSection_zero (ho : u ∈ Jᗮ) (hn : ‖u‖ = 1) : w.unitSection J u 0 = u := by
  have he := projection_congr (w.deform_zero J)
  rw [unitSection, residual, he, flow_zero, LinearMap.id_apply,
    (J.starProjection_apply_eq_zero_iff).mpr ho, sub_zero]
  simp [direction, hn]

theorem continuous_section (hu : u ∉ J) : Continuous (w.unitSection J u) := by
  have h : Continuous (w.residual J u) :=
    (w.continuous_flow u).sub ((w.continuous_projection J).clm_apply (w.continuous_flow u))
  rw [continuous_iff_continuousAt]
  exact fun t => tendsto_direction (h.tendsto t) (w.residual_nonzero J hu t)

theorem residual_representative {v : H} (hv : v ∈ J) (c : ℂ) (t : ℝ≥0) :
    w.residual J (v + c • u) t = c • w.residual J u t := by
  have h : w.flow t v ∈ w.deform J t := mem_map.mpr ⟨v,hv,rfl⟩
  rw [residual, residual, map_add, map_smul, map_add, map_smul,
    starProjection_eq_self_iff.mpr h, add_sub_add_left_eq_sub, smul_sub]

theorem residual_limit {v : H} (h : Triangular σ p v) (hp : p ∉ pivots σ J) :
    Tendsto (fun t : ℝ≥0 => ((w.a (σ p) ^ (t : ℝ) : ℝ) : ℂ)⁻¹ • w.residual J v t)
      atTop (𝓝 (axis (σ p))) := by
  have hx := w.scaled_tendsto h
  have hl := hx.sub (tendsto_apply (w.projection_limit J) hx)
  rw [((terminal σ J).starProjection_apply_eq_zero_iff).mpr (axis_orthogonal σ J hp),
    sub_zero] at hl
  refine hl.congr' (Eventually.of_forall fun t => ?_)
  simp only [scaled, map_smul, residual, smul_sub]

/-- For a fixed triangular representative `v + c • u`, the endpoint phase
is the phase of `c⁻¹`. -/
theorem section_limit_of_representative {v : H} {c : ℂ} (hv : v ∈ J) (hc : c ≠ 0)
    (ht : Triangular σ p (v + c • u)) (hp : p ∉ pivots σ J) :
    Tendsto (w.unitSection J u) atTop (𝓝 (direction (c⁻¹ • axis (σ p)))) := by
  have hne : c⁻¹ • axis (σ p) ≠ 0 := by
    apply smul_ne_zero (inv_ne_zero hc)
    exact norm_ne_zero_iff.mp (by simp)
  have hl := (w.residual_limit J ht hp).const_smul c⁻¹
  refine (tendsto_direction hl hne).congr' (Eventually.of_forall fun t => ?_)
  rw [residual_representative J w hv, smul_comm, inv_smul_smul₀ hc,
    ← Complex.ofReal_inv, direction_smul_pos (inv_pos.mpr (Real.rpow_pos_of_pos (w.pos _) _))]
  rfl

/-- The endpoint is a unit complex phase times the axis at the unique new pivot. -/
theorem section_limit (hu : u ∉ J) :
    ∃ (p : ℕ) (ω : ℂ), pivots σ (J ⊔ ℂ ∙ u) \ pivots σ J = {p} ∧ ‖ω‖ = 1 ∧
      Tendsto (w.unitSection J u) atTop (𝓝 (ω • axis (σ p))) := by
  obtain ⟨p, he⟩ := extra_pivot σ J hu
  have hp : p ∈ pivots σ (J ⊔ ℂ ∙ u) \ pivots σ J := he.symm ▸ Set.mem_singleton p
  obtain ⟨v,c,hv,hc,ht⟩ := extra_representative J hp
  let ω : ℂ := (‖c⁻¹ • axis (σ p)‖ : ℂ)⁻¹ * c⁻¹
  have hω : direction (c⁻¹ • axis (σ p)) = ω • axis (σ p) := by
    rw [direction, smul_smul]
  refine ⟨p,ω,he,?_,hω ▸ w.section_limit_of_representative J hv hc ht hp.2⟩
  have hn := norm_direction (smul_ne_zero (inv_ne_zero hc)
    (show axis (σ p) ≠ 0 from norm_ne_zero_iff.mp (by simp)))
  rwa [hω, norm_smul, norm_axis, mul_one] at hn

end Weights
end Wavelets.Fiber
