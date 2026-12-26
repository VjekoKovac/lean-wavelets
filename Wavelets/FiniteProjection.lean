module

public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Analysis.InnerProductSpace.LinearMap

/-!
# Continuity of orthogonal projections from moving bases

For Section 3 of *Wavelets Connectivity Problem* we only need the continuity
consequence of the basis gap estimate. We prove it by a finite sequence of
orthogonal rank-one updates. The limit family must be independent, the
approximating families need only have the specified spans.
-/

@[expose] public section

noncomputable section
namespace Wavelets.Fiber

open Filter Topology Submodule InnerProductSpace
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {α : Type*} {l : Filter α}

theorem projection_congr {J K : Submodule ℂ E}
    [J.HasOrthogonalProjection] [K.HasOrthogonalProjection] (h : J = K) :
    J.starProjection = K.starProjection := by
  subst K
  rfl

theorem projection_add_of_orthogonal {J K : Submodule ℂ E}
    [FiniteDimensional ℂ J] [FiniteDimensional ℂ K] (h : K ≤ Jᗮ) :
    (J ⊔ K).starProjection = J.starProjection + K.starProjection := by
  apply ContinuousLinearMap.ext
  intro x
  rw [add_apply]
  apply eq_starProjection_of_mem_orthogonal
  · exact Submodule.add_mem_sup (J.starProjection_apply_mem x) (K.starProjection_apply_mem x)
  rw [← inf_orthogonal, Submodule.mem_inf]
  constructor
  · rw [← sub_sub]
    exact Jᗮ.sub_mem (sub_starProjection_mem_orthogonal _) (h (K.starProjection_apply_mem x))
  · rw [add_comm, ← sub_sub]
    have h' : J ≤ Kᗮ := le_trans J.le_orthogonal_orthogonal (orthogonal_le h)
    exact Kᗮ.sub_mem (sub_starProjection_mem_orthogonal _) (h' (J.starProjection_apply_mem x))

/-- Subtracting the old projection does not change the enlarged space. -/
theorem sup_residual (J : Submodule ℂ E) [J.HasOrthogonalProjection] (x : E) :
    J ⊔ ℂ ∙ x = J ⊔ ℂ ∙ (x - J.starProjection x) := by
  have hp := J.starProjection_apply_mem x
  apply le_antisymm
  · refine sup_le le_sup_left ((span_singleton_le_iff_mem _ _).mpr ?_)
    exact Submodule.mem_sup.mpr ⟨_, hp, _, mem_span_singleton_self _, add_sub_cancel _ _⟩
  · refine sup_le le_sup_left ((span_singleton_le_iff_mem _ _).mpr ?_)
    exact (J ⊔ ℂ ∙ x).sub_mem (mem_sup_right (mem_span_singleton_self _)) (mem_sup_left hp)

/-- Adding one column updates the projector by the projector on its residual. -/
theorem projection_update (J : Submodule ℂ E) [FiniteDimensional ℂ J] (x : E) :
    (J ⊔ ℂ ∙ x).starProjection = J.starProjection + (ℂ ∙ (x - J.starProjection x)).starProjection :=
  (projection_congr (sup_residual J x)).trans
    (projection_add_of_orthogonal ((span_singleton_le_iff_mem _ _).mpr
      (sub_starProjection_mem_orthogonal _)))

theorem residual_ne_zero {J : Submodule ℂ E} [J.HasOrthogonalProjection]
    {x : E} (hx : x ∉ J) : x - J.starProjection x ≠ 0 :=
  sub_ne_zero.mpr fun h => hx ((J.starProjection_eq_self_iff).mp h.symm)

/-- Evaluation is jointly continuous for operator-norm convergence. -/
theorem tendsto_apply {P : α → E →L[ℂ] E} {Q : E →L[ℂ] E}
    {x : α → E} {y : E} (hP : Tendsto P l (𝓝 Q)) (hx : Tendsto x l (𝓝 y)) :
    Tendsto (fun t => P t (x t)) l (𝓝 (Q y)) := by
  have hc : Continuous (fun z : (E →L[ℂ] E) × E => z.1 z.2) :=
    continuous_fst.clm_apply continuous_snd
  exact (hc.tendsto (Q,y)).comp (hP.prodMk_nhds hx)

private theorem projected_line (v : E) :
    (ℂ ∙ v).starProjection = ((‖v‖ ^ 2 : ℝ) : ℂ)⁻¹ • rankOne ℂ v v := by
  apply ContinuousLinearMap.ext
  intro x
  rw [starProjection_singleton, smul_apply, rankOne_apply,
    smul_smul, div_eq_mul_inv, mul_comm]
  rfl

theorem tendsto_projected_line {x : α → E} {y : E}
    (hx : Tendsto x l (𝓝 y)) (hy : y ≠ 0) :
    Tendsto (fun t => (ℂ ∙ x t).starProjection) l (𝓝 (ℂ ∙ y).starProjection) := by
  simp_rw [projected_line]
  have hr : Continuous (fun v : E => rankOne ℂ v v) :=
    ((rankOne ℂ (E := E) (F := E)).flip.continuous).clm_apply continuous_id
  exact ((hx.norm.pow 2).ofReal.inv₀ (by simp [hy])).smul ((hr.tendsto y).comp hx)

variable {ι : Type*}

local instance finitePartialSpan (f : ι → E) (s : Finset ι) :
    FiniteDimensional ℂ (span ℂ (f '' (s : Set ι))) :=
  FiniteDimensional.span_of_finite ℂ (s.finite_toSet.image f)

private def partialProjection (f : ι → E) (s : Finset ι) : E →L[ℂ] E :=
  (span ℂ (f '' (s : Set ι))).starProjection

private theorem partialProjection_insert [DecidableEq ι] (f : ι → E) (s : Finset ι) (i : ι) :
    partialProjection f (insert i s) = partialProjection f s +
      (ℂ ∙ (f i - partialProjection f s (f i))).starProjection := by
  refine (projection_congr (K := span ℂ (f '' (s : Set ι)) ⊔ ℂ ∙ f i) ?_).trans
    (projection_update _ _)
  rw [Finset.coe_insert, Set.image_insert_eq, span_insert, sup_comm]

private theorem partialProjection_limit {f : α → ι → E} {v : ι → E}
    (hf : ∀ i, Tendsto (fun t => f t i) l (𝓝 (v i))) (hv : LinearIndependent ℂ v)
    (s : Finset ι) :
    Tendsto (fun t => partialProjection (f t) s) l (𝓝 (partialProjection v s)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h (g : ι → E) : partialProjection g ∅ = 0 := by
      unfold partialProjection
      exact (projection_congr (K := ⊥) (by simp)).trans starProjection_bot
    simp_rw [h]
    exact tendsto_const_nhds
  | @insert i s hi ih =>
    simp_rw [partialProjection_insert]
    refine ih.add (tendsto_projected_line ((hf i).sub (tendsto_apply ih (hf i))) ?_)
    exact residual_ne_zero (hv.notMem_span_image (s := (s : Set ι)) hi)

/-- Operator-norm convergence of orthogonal projections from convergence of
a finite family of generators to an independent family. -/
theorem tendsto_projection [Finite ι] {f : α → ι → E} {v : ι → E}
    {J : α → Submodule ℂ E} {K : Submodule ℂ E}
    [∀ t, FiniteDimensional ℂ (J t)] [FiniteDimensional ℂ K]
    (hf : ∀ i, Tendsto (fun t => f t i) l (𝓝 (v i))) (hv : LinearIndependent ℂ v)
    (hJ : ∀ t, span ℂ (Set.range (f t)) = J t) (hK : span ℂ (Set.range v) = K) :
    Tendsto (fun t => (J t).starProjection) l (𝓝 K.starProjection) := by
  let := Fintype.ofFinite ι
  have h (g : ι → E) (S : Submodule ℂ E) [FiniteDimensional ℂ S]
      (hs : span ℂ (Set.range g) = S) : partialProjection g Finset.univ = S.starProjection := by
    unfold partialProjection
    exact projection_congr (by simp [hs])
  rw [← h v K hK]
  exact (partialProjection_limit hf hv Finset.univ).congr' (Eventually.of_forall
    (fun t => h (f t) (J t) (hJ t)))

end Wavelets.Fiber
