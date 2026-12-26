module

public import Wavelets.Core
public import Wavelets.FinitePath
public import Mathlib.MeasureTheory.Function.ContinuousMapDense

/-!
# Density of dyadic dilates after deformation

The first-coordinate argument in Section 4 can be made without invoking
a separate pointwise spectral limit theorem. We approximate an arbitrary
frequency vector by a compactly supported one. After sufficient contraction
the latter occupies only coordinate zero in each fiber. A pointwise estimate
then uses the ability to match this coordinate in the new core at no
increase in norm.
-/

@[expose] public section

noncomputable section
namespace Wavelets.Fiber

open Filter Topology MeasureTheory Submodule Set
open scoped ENNReal NNReal lp InnerProductSpace

theorem Weights.deform_match {σ : ℕ ≃ ℤ} (w : Weights σ) (hσ : σ 0 = 0)
    (J : Submodule ℂ H) (t : ℝ≥0) :
    ∀ v ∈ J, ∃ z ∈ w.deform J t, z 0 = v 0 ∧ ‖z‖ ≤ ‖v‖ := by
  intro v hv
  refine ⟨w.scaled 0 v t, (w.deform J t).smul_mem _ (mem_map.mpr ⟨v,hv,rfl⟩), ?_, ?_⟩
  · rw [w.scaled_apply, hσ, div_self (w.pos _).ne', Real.one_rpow, Complex.ofReal_one, one_mul]
  · apply lp.norm_mono (by norm_num)
    intro k
    obtain ⟨n,rfl⟩ := σ.surjective k
    have hn := (div_pos (w.pos (σ n)) (w.pos (σ 0))).le
    rw [w.scaled_apply, norm_mul, Complex.norm_of_nonneg (Real.rpow_nonneg hn _)]
    apply mul_le_of_le_one_left (norm_nonneg _)
    exact Real.rpow_le_one hn ((div_le_one (w.pos _)).mpr (w.anti.antitone (Nat.zero_le n))) t.2

theorem terminal_match {σ : ℕ ≃ ℤ} (hσ : σ 0 = 0) (J : Submodule ℂ H) :
    ∀ v ∈ J, ∃ z ∈ terminal σ J, z 0 = v 0 ∧ ‖z‖ ≤ ‖v‖ := by
  intro v hv
  by_cases hz : v 0 = 0
  · exact ⟨0, zero_mem _, hz.symm, by simp⟩
  have he : axis 0 ∈ terminal σ J := by
    have ht := (first_axis_iff σ J).mpr ⟨v,hv,by rwa [hσ]⟩
    rwa [hσ] at ht
  refine ⟨v 0 • axis 0, (terminal σ J).smul_mem _ he, ?_, ?_⟩
  · rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, axis_self, mul_one]
  · rw [norm_smul, norm_axis, mul_one]
    exact lp.norm_apply_le_norm (by norm_num) _ _

/-- A comparison vector `z` occupies only coordinate zero. Its error can
therefore replace the tail norm without introducing any measurable choice. -/
theorem match_bound (J K : Submodule ℂ H) [J.HasOrthogonalProjection]
    (hK : ∀ v ∈ J, ∃ w ∈ K, w 0 = v 0 ∧ ‖w‖ ≤ ‖v‖)
    {x z : H} (hx : x ∈ Kᗮ) (hz : ∀ k : ℤ, k ≠ 0 → z k = 0) :
    ‖x‖ ≤ ‖x - J.starProjection x‖ + 2 * ‖x - z‖ := by
  by_cases hx' : x = 0
  · simp [hx']
  let v := J.starProjection x
  obtain ⟨w, hw, h0, hle⟩ := hK v (J.starProjection_apply_mem x)
  have he : z = lp.single 2 0 (z 0) := by
    apply lp.ext
    funext k
    by_cases hk : k = 0
    · subst k
      rw [lp.single_apply_self]
    · rw [hz k hk, lp.single_apply_ne _ _ _ hk]
  have hzero : ⟪v-w,z⟫_ℂ = 0 := by
    rw [he, lp.inner_single_right, lp.coeFn_sub, Pi.sub_apply, h0, sub_self, inner_zero_left]
  have hsplit : ⟪x,x⟫_ℂ = ⟪x-v,x⟫_ℂ + ⟪v-w,x-z⟫_ℂ := by
    rw [inner_sub_right, hzero, inner_sub_left, inner_sub_left, inner_right_of_mem_orthogonal hw hx]
    abel
  have hu : ‖v - w‖ ≤ 2 * ‖x‖ := by
    have hv : ‖v‖ ≤ ‖x‖ := J.norm_starProjection_apply_le _
    exact (norm_sub_le _ _).trans (by linarith)
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr hx')
  calc
    ‖x‖ * ‖x‖ = ‖⟪x,x⟫_ℂ‖ := by
      rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_of_nonneg
        (norm_nonneg _), sq]
    _ ≤ ‖x-v‖ * ‖x‖ + ‖v-w‖ * ‖x-z‖ := by
      rw [hsplit]
      exact (norm_add_le _ _).trans (add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _))
    _ ≤ ‖x-v‖ * ‖x‖ + 2 * ‖x‖ * ‖x-z‖ :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_right hu (norm_nonneg _))
    _ = _ := by dsimp [v]; ring

/-- Lift the pointwise estimate to the section norm. -/
theorem section_bound (x y z : Sections)
    (h : ∀ᵐ ξ ∂base, ‖x ξ‖ ≤ ‖x ξ - y ξ‖ + 2 * ‖x ξ - z ξ‖) :
    ‖x‖ ≤ ‖x-y‖ + 2 * ‖x-z‖ := by
  let N (u : Sections) : Lp ℝ 2 base := (Lp.memLp u).norm.toLp _
  have hn (u : Sections) : ‖N u‖ = ‖u‖ := by
    rw [show N u = (Lp.memLp u).norm.toLp _ by rfl, Lp.norm_toLp,
      eLpNorm_norm _ (Lp.aestronglyMeasurable u), Lp.norm_def]
  calc
    ‖x‖ ≤ ‖N (x-y) + (2 : ℝ) • N (x-z)‖ := by
      apply Lp.norm_le_norm_of_ae_le
      filter_upwards [h, Lp.coeFn_add (N (x-y)) ((2:ℝ) • N (x-z)),
        Lp.coeFn_smul (2:ℝ) (N (x-z)), (Lp.memLp (x-y)).norm.coeFn_toLp,
        (Lp.memLp (x-z)).norm.coeFn_toLp, Lp.coeFn_sub x y, Lp.coeFn_sub x z]
        with ξ hh ha hb hc hd hy hz
      change N (x-y) ξ = ‖(x-y) ξ‖ at hc
      change N (x-z) ξ = ‖(x-z) ξ‖ at hd
      rw [ha, Pi.add_apply, hb, Pi.smul_apply, smul_eq_mul, hc, hd, hy, hz,
        Pi.sub_apply, Pi.sub_apply]
      exact hh.trans (Real.le_norm_self _)
    _ ≤ ‖N (x-y)‖ + ‖(2:ℝ) • N (x-z)‖ := norm_add_le _ _
    _ = _ := by rw [norm_smul, hn, hn]; norm_num

theorem below_tendsto {f : Wavelets.H} (hf : BasisFor f) (g : Wavelets.H) :
    Tendsto (fun n : ℕ => (below f n).starProjection g) atTop (𝓝 g) := by
  apply starProjection_tendsto_self (fun n : ℕ => below f n)
    (fun _ _ h => below_mono f (by exact_mod_cast h)) g
  apply ge_of_eq
  rw [Submodule.topologicalClosure_eq_top_iff]
  apply eq_bot_iff.mpr
  intro x hx
  refine hf.total fun i => inner_right_of_mem_orthogonal ?_ hx
  exact le_iSup (fun n : ℕ => below f n) (i.1.toNat + 1)
    (system_mem_below (by omega))

theorem contracted_error {f : Wavelets.H} (hf : BasisFor f) (g : Wavelets.H) :
    Tendsto (fun n : ℕ => ‖D (-(n:ℤ)) g - (core f).starProjection (D (-(n:ℤ)) g)‖)
      atTop (𝓝 0) := by
  have ht := tendsto_iff_norm_sub_tendsto_zero.mp (below_tendsto hf g)
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) ht
  let v := (below f n).starProjection g
  have hv : D (-(n:ℤ)) v ∈ core f := by
    simpa [core] using (shift_below f (n:ℤ) (-(n:ℤ)) v).mpr
      ((below f (n:ℤ)).starProjection_apply_mem _)
  rw [starProjection_minimal]
  refine (ciInf_le (by exact ⟨0, forall_mem_range.mpr (fun _ => norm_nonneg _)⟩)
    (⟨_,hv⟩ : core f)).trans_eq ?_
  change ‖D (-(n:ℤ)) g - D (-(n:ℤ)) v‖ = ‖v - g‖
  rw [← map_sub, LinearIsometry.norm_map, norm_sub_rev]

theorem eventually_central {φ : ℝ → ℂ} (hφ : HasCompactSupport φ)
    (hmem : MemLp φ 2 volume) :
    ∀ᶠ n : ℕ in atTop, ∀ᵐ ξ ∂base, ∀ k : ℤ, k ≠ 0 →
      fiberize (D (-(n:ℤ)) (hmem.toLp _)) ξ k = 0 := by
  obtain ⟨r, hr⟩ := hφ.isCompact.isBounded.subset_closedBall (0 : ℝ)
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ) < 2 by norm_num)).eventually
    (eventually_gt_atTop (2*r))] with n hn
  have hd := D_apply (-(n:ℤ)) (hmem.toLp _)
  simp only [neg_neg,zpow_natCast] at hd
  filter_upwards [ae_restrict_mem (μ := volume) (show MeasurableSet cell from measurableSet_Ico),
    fiberize_apply (D (-(n:ℤ)) (hmem.toLp _)), ae_cell_iff.mp hd,
    ae_cell_iff.mp ((qmp (show (2:ℝ)^n ≠ 0 by positivity)).ae hmem.coeFn_toLp)]
    with ξ hξ hf hd he
  intro k hk
  have hk' : (1:ℝ)/2 ≤ |ξ + k| := by
    rcases lt_or_gt_of_ne hk with hk|hk
    · have h : (k : ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
      exact le_trans (by linarith [hξ.2]) (neg_le_abs _)
    · have h : 1 ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
      exact le_trans (by linarith [hξ.1]) (le_abs_self _)
  have hz : φ (2^n * (ξ + k)) = 0 := by
    by_contra h
    have hu := hr (subset_closure (show 2^n * (ξ + k) ∈ Function.support φ from h))
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ (2:ℝ)^n)] at hu
    linarith [mul_le_mul_of_nonneg_left hk' (show 0 ≤ (2:ℝ)^n by positivity)]
  rw [hf k, hd k, he k, hz, smul_zero]

/-- Contracting an orthogonal vector forces its norm to vanish. -/
theorem density (f g : Wavelets.H) (hf : BasisFor f)
    (J : ℝ → Submodule ℂ H) [∀ ξ, (J ξ).HasOrthogonalProjection]
    (hJ : Projects (core f) J) (K : ℝ → Submodule ℂ H)
    (hK : ∀ᵐ ξ ∂base, ∀ v ∈ J ξ, ∃ w ∈ K ξ, w 0 = v 0 ∧ ‖w‖ ≤ ‖v‖)
    (hg : ∀ n : ℕ, ∀ᵐ ξ ∂base, fiberize (D (-(n:ℤ)) g) ξ ∈ (K ξ)ᗮ) : g = 0 := by
  by_contra hg'
  let ε := ‖g‖ / 4
  have hε : 0 < ε := div_pos (norm_pos_iff.mpr hg') (by norm_num)
  obtain ⟨φ,hφ,hclose,_,hmem⟩ := (Lp.memLp g).exists_hasCompactSupport_eLpNorm_sub_le
    ENNReal.ofNat_ne_top (ENNReal.ofReal_pos.mpr hε).ne'
  have hc : ‖g - hmem.toLp _‖ ≤ ε := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hclose
    rwa [ENNReal.toReal_ofReal hε.le, ← Lp.norm_toLp _ ((Lp.memLp g).sub hmem), MemLp.toLp_sub (Lp.memLp g) hmem,
      Lp.toLp_coeFn] at h
  obtain ⟨n,hz,he⟩ := ((eventually_central hφ hmem).and
    ((contracted_error hf g).eventually (gt_mem_nhds hε))).exists
  let x := D (-(n:ℤ)) g
  let y := (core f).starProjection x
  let z := D (-(n:ℤ)) (hmem.toLp _)
  have h : ‖fiberize x‖ ≤ ‖fiberize x - fiberize y‖ + 2 * ‖fiberize x - fiberize z‖ := by
    apply section_bound
    filter_upwards [hJ x, hK, hg n, hz] with ξ hJξ hKξ hgξ hzξ
    rw [show fiberize y ξ = (J ξ).starProjection (fiberize x ξ) from hJξ]
    exact match_bound _ _ hKξ hgξ hzξ
  rw [← map_sub, ← map_sub, LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map,
    LinearIsometryEquiv.norm_map] at h
  have hy : ‖x - y‖ < ε := he
  have hxz : ‖x - z‖ ≤ ε := by
    unfold x z
    rwa [← map_sub, LinearIsometry.norm_map]
  have hx : ‖x‖ = ‖g‖ := LinearIsometry.norm_map _ _
  unfold ε at *
  linarith

end Wavelets.Fiber
