module

public import Wavelets.RangeDefs

/-! # The trace of a fiber projection
Enumerating an orthonormal basis of the range is unnecessary. Exchanging
nonnegative sums works even for an arbitrary index type and makes an
infinite-dimensional range incompatible with finite diagonal sum.
-/

@[expose] public section

noncomputable section
namespace Wavelets.Fiber

open Filter Topology MeasureTheory Submodule
open scoped ENNReal lp InnerProductSpace

theorem seq_enorm_sq {ι : Type*} (x : ℓ²(ι, ℂ)) : ‖x‖ₑ ^ 2 = ∑' k, ‖x k‖ₑ ^ 2 := by
  have hs : HasSum (fun i => ‖x i‖ ^ 2) (‖x‖ ^ 2) := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
      lp.hasSum_norm (by simp : 0 < (2 : ENNReal).toReal) x
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _) 2, ← hs.tsum_eq,
    ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hs.summable]
  exact tsum_congr fun k => by rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

theorem trace_basis (J : Submodule ℂ H) [J.HasOrthogonalProjection]
    {ι : Type*} (b : HilbertBasis ι ℂ J) :
    ∑' k, diag J k = ∑' _ : ι, (1 : ℝ≥0∞) := by
  have he (k) : diag J k = ∑' i, ‖(b i : H) k‖ₑ ^ 2 := by
    rw [diag, starProjection_apply]
    change ‖J.orthogonalProjectionOnto (axis k)‖ₑ ^ 2 = _
    rw [← ofReal_norm, ← b.repr.norm_map (J.orthogonalProjectionOnto (axis k)),
      ofReal_norm, seq_enorm_sq]
    apply tsum_congr
    intro i
    rw [HilbertBasis.repr_apply_apply, inner_orthogonalProjectionOnto_eq_of_mem_left, axis,
      lp.inner_single_right, RCLike.inner_apply, one_mul, ← ofReal_norm, RCLike.norm_conj,
      ofReal_norm]
  simp_rw [he]
  rw [ENNReal.tsum_comm]
  apply tsum_congr
  intro i
  rw [← enorm_sq, ← ofReal_norm]
  change ENNReal.ofReal ‖b i‖ ^ 2 = 1
  simp [b.orthonormal.1 i]

theorem trace_rank (J : Submodule ℂ H) [J.HasOrthogonalProjection]
    (h : (∑' k, diag J k) ≠ ∞) :
    FiniteDimensional ℂ J ∧ ∑' k, diag J k = (Module.finrank ℂ J : ℝ≥0∞) := by
  have hc : IsClosed (J : Set H) := by
    simpa only [Submodule.orthogonal_orthogonal] using Jᗮ.isClosed_orthogonal
  have : CompleteSpace J := hc.completeSpace_coe
  obtain ⟨s,b,_⟩ := exists_hilbertBasis ℂ J
  rw [trace_basis J b] at h ⊢
  rcases finite_or_infinite s with hs | hs
  · let := Fintype.ofFinite s
    let B := b.toOrthonormalBasis.toBasis
    refine ⟨Module.Finite.of_basis B, ?_⟩
    rw [Module.finrank_eq_card_basis B, tsum_fintype]
    simp
  · exact (h (ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero)).elim

end Wavelets.Fiber
