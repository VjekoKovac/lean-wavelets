module

public import Wavelets.Duality
public import Wavelets.FinitePath

/-! # Trivial intersection of descending dilates

This proves the finite-multiplicity intersection criterion used in §2.
For a test vector with unit fibers, every positive dilate still has unit
fibers. Its coordinates decay uniformly as 2^(-n/2), so almost every fiber
tends weakly to zero. Projection on each fixed finite-dimensional subspace
then tends to zero in norm. We use only the measurable projection onto
the line spanned by the fiber of the dilated candidate. Thus neither
measurability of the given field nor a uniform dimension bound is needed.
-/

@[expose] public section

noncomputable section

open MeasureTheory Submodule Filter Topology
open scoped ENNReal InnerProductSpace lp

namespace Wavelets

namespace Intersection

/-- Bounded sequences in ℓ² converging coordinatewise to zero converge weakly. -/
theorem weak_zero {u : ℕ → Fiber.H} (hb : ∀ n, ‖u n‖ = 1)
    (hc : ∀ k, Tendsto (fun n => u n k) atTop (𝓝 0)) (v : Fiber.H) :
    Tendsto (fun n => ⟪v, u n⟫_ℂ) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hsum : Tendsto (fun s : Finset ℤ => ∑ i ∈ s, lp.single 2 i (v i) : Finset ℤ → Fiber.H)
      atTop (𝓝 v) := lp.hasSum_single (by norm_num) v
  obtain ⟨s,hs⟩ := (Metric.tendsto_nhds.mp hsum (ε/2) (half_pos hε)).exists
  let w : Fiber.H := ∑ i ∈ s, lp.single 2 i (v i)
  have he : ‖v-w‖ < ε/2 := by rw [← dist_eq_norm, dist_comm]; exact hs
  have hw : Tendsto (fun n => ⟪w,u n⟫_ℂ) atTop (𝓝 0) := by
    simp only [w, sum_inner, lp.inner_single_left, RCLike.inner_apply]
    have hlim := tendsto_finsetSum s (fun i _ => (hc i).mul_const (starRingEnd ℂ (v i)))
    simpa using hlim
  filter_upwards [Metric.tendsto_nhds.mp hw (ε/2) (half_pos hε)] with n hn
  rw [dist_zero_right] at hn ⊢
  have hu := norm_inner_le_norm (𝕜 := ℂ) (v-w) (u n)
  rw [hb, mul_one, inner_sub_left] at hu
  exact (norm_le_norm_sub_add _ _).trans_lt (by linarith)

/-- A finite-dimensional projection converts the preceding weak limit into a norm limit. -/
theorem projected_zero (J : Submodule ℂ Fiber.H) [FiniteDimensional ℂ J]
    {u : ℕ → Fiber.H} (hb : ∀ n, ‖u n‖ = 1)
    (hc : ∀ k, Tendsto (fun n => u n k) atTop (𝓝 0)) :
    Tendsto (fun n => J.starProjection (u n)) atTop (𝓝 0) := by
  let b := stdOrthonormalBasis ℂ J
  have ht := tendsto_finsetSum Finset.univ (fun i _ =>
    (weak_zero hb hc (b i)).smul_const (b i : Fiber.H))
  simpa only [b.starProjection_eq_sum_rankOne, sum_apply,
    InnerProductSpace.rankOne_apply, zero_smul, Finset.sum_const_zero] using ht

theorem line_zero (J : Submodule ℂ Fiber.H) [FiniteDimensional ℂ J]
    {u v : ℕ → Fiber.H} (hb : ∀ n, ‖u n‖ = 1)
    (hc : ∀ k, Tendsto (fun n => u n k) atTop (𝓝 0)) (hv : ∀ n, v n ∈ J) :
    Tendsto (fun n => (ℂ ∙ v n).starProjection (u n)) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have h := (projected_zero J hb hc).norm
  rw [norm_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun _ => norm_nonneg _) ?_
  intro n
  have he := starProjection_comp_starProjection_of_le ((span_singleton_le_iff_mem _ J).mpr (hv n))
  have hi := (ℂ ∙ v n).norm_starProjection_apply_le (J.starProjection (u n))
  rw [← ContinuousLinearMap.comp_apply, he] at hi
  exact hi

variable {w : H}

theorem unit_dilate (hw : ∀ᵐ ξ ∂Fiber.base, ‖Fiber.fiberize w ξ‖ = 1) (n : ℕ) :
    ∀ᵐ ξ ∂Fiber.base, ‖Fiber.fiberize (D n w) ξ‖ = 1 := by
  apply (modulation_onb _).mp
  have h := (modulation_onb w).mpr hw
  rw [orthonormal_iff_ite] at h ⊢
  intro i j
  simp only [M_D_nat, LinearIsometry.inner_map_map, h]
  simp [mul_right_inj' (show (2:ℤ)^n ≠ 0 by positivity)]

theorem coord_zero (hw : ∀ᵐ ξ ∂Fiber.base, ‖Fiber.fiberize w ξ‖ = 1) :
    ∀ᵐ ξ ∂Fiber.base, ∀ k, Tendsto (fun n : ℕ => Fiber.fiberize (D n w) ξ k) atTop (𝓝 0) := by
  have hw' : ∀ᵐ x ∂volume, ‖w x‖ ≤ 1 := by
    rw [Fiber.ae_cell_iff]
    filter_upwards [hw, Fiber.fiberize_apply w] with ξ hξ he
    intro k
    rw [← he, ← hξ]
    exact lp.norm_apply_le_norm two_ne_zero _ _
  have hn (n : ℕ) : ∀ᵐ x ∂volume,
      ‖D n w x‖ ≤ Real.sqrt ((2:ℝ)⁻¹ ^ n) := by
    filter_upwards [D_apply n w, (qmp (show (2:ℝ) ^ (-(n:ℤ)) ≠ 0 by positivity)).ae hw']
      with x hx hx'
    rw [hx, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow,
      zpow_neg, zpow_natCast]
    rw [zpow_neg,zpow_natCast] at hx'
    exact mul_le_of_le_one_right (Real.sqrt_nonneg _) hx'
  have hb (n : ℕ) : ∀ᵐ ξ ∂Fiber.base, ∀ k,
      ‖Fiber.fiberize (D n w) ξ k‖ ≤ Real.sqrt ((2:ℝ)⁻¹ ^ n) := by
    filter_upwards [Fiber.ae_cell_iff.mp (hn n), Fiber.fiberize_apply (D n w)] with ξ hξ he
    exact fun k => by rw [he]; exact hξ k
  have hl := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 2⁻¹) (by norm_num)).sqrt
  rw [Real.sqrt_zero] at hl
  filter_upwards [ae_all_iff.mpr hb] with ξ hξ
  intro k
  exact tendsto_zero_iff_norm_tendsto_zero.mpr
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hl
      (fun _ => norm_nonneg _) (fun n => hξ n k))

theorem test {J : ℝ → Submodule ℂ Fiber.H}
    (hJ : ∀ᵐ ξ ∂Fiber.base, FiniteDimensional ℂ (J ξ)) {g : H}
    (h : ∀ n : ℕ, ∀ᵐ ξ ∂Fiber.base, Fiber.fiberize (D (n:ℤ) g) ξ ∈ J ξ)
    (hw : ∀ᵐ ξ ∂Fiber.base, ‖Fiber.fiberize w ξ‖ = 1) : ⟪w,g⟫_ℂ = 0 := by
  have := Duality.finite_base
  let u := fun n : ℕ => Fiber.fiberize (D n w)
  let v := fun n : ℕ => Fiber.fiberize (D n g)
  let p := fun n ξ => (ℂ ∙ v n ξ).starProjection (u n ξ)
  have hp (n) : StronglyMeasurable (p n) :=
    Fiber.stronglyMeasurable_projected_line (Lp.stronglyMeasurable _) (Lp.stronglyMeasurable _)
  have hb (n) : ∀ᵐ ξ ∂Fiber.base, ‖p n ξ‖ ≤ 1 := by
    filter_upwards [unit_dilate hw n] with ξ hξ
    exact ((ℂ ∙ v n ξ).norm_starProjection_apply_le (u n ξ)).trans_eq hξ
  have hm (n) : MemLp (p n) 2 Fiber.base :=
    MemLp.of_bound (hp n).aestronglyMeasurable 1 (hb n)
  have ht : ∀ᵐ ξ ∂Fiber.base, Tendsto (fun n => p n ξ) atTop (𝓝 0) := by
    filter_upwards [hJ, ae_all_iff.mpr h, ae_all_iff.mpr (unit_dilate hw), coord_zero hw]
      with ξ hξ hξ' he hc
    exact line_zero (J ξ) he hc hξ'
  let P := fun n => (hm n).toLp (p n)
  have hl : Tendsto (fun n => ‖P n‖) atTop (𝓝 0) := by
    have hz : Tendsto (fun n => ∫ ξ, ‖p n ξ‖ ^ 2 ∂Fiber.base) atTop
        (𝓝 (∫ _ : ℝ, (0:ℝ) ∂Fiber.base)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ => (1:ℝ))
        (fun n => ((hp n).norm.measurable.pow_const 2).aestronglyMeasurable)
        (integrable_const _) (fun n => ?_) ?_
      · filter_upwards [hb n] with ξ hξ
        simpa [Real.norm_of_nonneg (sq_nonneg _)] using
          pow_le_pow_left₀ (norm_nonneg _) hξ 2
      · filter_upwards [ht] with ξ hξ
        simpa using hξ.norm.pow 2
    simpa only [integral_zero, Real.sqrt_zero, ← Fiber.norm_sq_toLp (hm _),
      Real.sqrt_sq (norm_nonneg _)] using hz.sqrt
  have hle (n) : ‖⟪w,g⟫_ℂ‖ ≤ ‖P n‖ * ‖g‖ := by
    have he : ⟪w,g⟫_ℂ = ⟪P n,v n⟫_ℂ := by
      rw [← (D n).inner_map_map w, ← Fiber.fiberize.inner_map_map (D n w)]
      change ⟪u n,v n⟫_ℂ = _
      rw [L2.inner_def, L2.inner_def]
      apply integral_congr_ae
      filter_upwards [(hm n).coeFn_toLp] with ξ hξ
      change _ = ⟪(hm n).toLp _ ξ, v n ξ⟫_ℂ
      rw [hξ]
      dsimp only [p]
      rw [inner_starProjection_left_eq_right,
        starProjection_eq_self_iff.mpr (mem_span_singleton_self _)]
    rw [he]
    simpa [v] using norm_inner_le_norm (𝕜 := ℂ) (P n) (v n)
  apply norm_le_zero_iff.mp
  simpa using ge_of_tendsto (hl.mul_const ‖g‖) (Eventually.of_forall hle)

end Intersection

/-- Triviality of the intersection of descending dilates for a field with
finite-dimensional fibers almost everywhere. -/
theorem intersection {J : ℝ → Submodule ℂ Fiber.H}
    (hJ : ∀ᵐ ξ ∂Fiber.base, FiniteDimensional ℂ (J ξ)) {g : H}
    (h : ∀ n : ℕ, ∀ᵐ ξ ∂Fiber.base, Fiber.fiberize (D (n:ℤ) g) ξ ∈ J ξ) : g = 0 := by
  have := Duality.finite_base
  have hk (k : ℤ) : ∀ᵐ ξ ∂Fiber.base, Fiber.fiberize g ξ k = 0 := by
    let w := Fiber.fiberize.symm (Lp.const 2 Fiber.base (Fiber.axis k))
    have hw : ∀ᵐ ξ ∂Fiber.base, Fiber.fiberize w ξ = Fiber.axis k := by
      unfold w
      rw [LinearIsometryEquiv.apply_symm_apply]
      exact Lp.coeFn_const 2 Fiber.base (Fiber.axis k)
    have ho : ∀ l, ⟪M l w,g⟫_ℂ = 0 := by
      intro l
      apply Intersection.test hJ h
      filter_upwards [hw, fiberize_M l w] with ξ he he'
      rw [he', he, norm_smul, norm_character, Fiber.norm_axis, one_mul]
    filter_upwards [hw, (modulation_orthogonal w g).mp ho] with ξ he he'
    simpa [he,Fiber.axis,lp.inner_single_left,RCLike.inner_apply] using he'
  apply Fiber.fiberize.injective
  rw [map_zero]
  apply Lp.ext
  filter_upwards [ae_all_iff.mpr hk, Lp.coeFn_zero Fiber.H 2 Fiber.base] with ξ hξ hz
  rw [hz]
  exact lp.ext (funext hξ)

end Wavelets
