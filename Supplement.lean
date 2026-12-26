module

public import Solution

/-! # The deformation preserves an initial MSF wavelet
Each detail vector occupies a single coordinate. The real positive
diagonal multiplier scales that vector by a positive constant and
keeps it orthogonal to the moving core. Normalization therefore
preserves the original complex phase, even at the infinite endpoint.
-/

@[expose] public section
noncomputable section
namespace Wavelets

open MeasureTheory Submodule Filter Topology
open scoped FourierTransform ENNReal NNReal unitInterval

theorem Fiber.Field.stationary (A : Fiber.Field ℝ) (ξ : ℝ) {k : ℤ}
    (hk : ∀ i, i ≠ k → A.u ξ i = 0) (t : ℝ≥0∞) : A.vector t ξ = A.u ξ := by
  have he (r : ℝ≥0) : A.moving r ξ = A.u ξ := by
    let a := (A.w ξ).a k ^ (r : ℝ)
    have ha : 0 < a := Real.rpow_pos_of_pos ((A.w ξ).pos k) _
    have hf : (A.w ξ).flow r (A.u ξ) = (a : ℂ) • A.u ξ := by
      apply lp.ext
      funext i
      rw [Fiber.Weights.flow_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
      by_cases hi : i = k
      · rw [hi]
      · rw [hk i hi, mul_zero, mul_zero]
    have ho : A.u ξ ∈ ((A.w ξ).deform (A.J ξ) r)ᗮ := by
      rw [Fiber.Weights.perp_deform, hf]
      exact smul_mem _ _ (A.detail ξ)
    rw [Fiber.Field.moving, Fiber.Weights.unitSection, Fiber.Weights.residual,
      hf, ((A.w ξ).deform (A.J ξ) r).starProjection_apply_eq_zero_iff.mpr
        (smul_mem _ _ ho), sub_zero,
      Fiber.direction_smul_pos ha]
    simp [Fiber.direction, A.unit]
  induction t using ENNReal.recTopCoe with
  | coe r => rw [A.vector_coe, he]
  | top =>
    rw [A.vector_top]
    exact tendsto_nhds_unique (A.tendsto_endpoint ξ)
      (by simp_rw [he]; exact tendsto_const_nhds)

theorem Realizes.signal_constant {ψ : H} {A : Fiber.Field ℝ}
    (h : Realizes (𝓕 ψ) A) (hψ : ψ ∈ MSF) (s : I) : A.signal s = ψ := by
  obtain ⟨E,hE,hmod⟩ := hψ
  apply (Lp.fourierTransformₗᵢ ℝ ℂ).injective
  change (𝓕 (A.signal s) : H) = 𝓕 ψ
  apply Lp.ext
  apply Fiber.ae_cell_iff.mpr
  filter_upwards [A.signal_apply s, h.section_eq, Fiber.fiberize_apply (𝓕 ψ),
    ae_restrict_of_ae hE.translates, Fiber.ae_cell_iff.mp hmod] with ξ hs hu hf ht hm
  obtain ⟨k,_,hk⟩ := unique_hit_of_sum_eq_one (fun i => ξ + (i : ℝ)) ht
  have hz : ∀ i, i ≠ k → A.u ξ i = 0 := by
    intro i hi
    rw [← hu,hf]
    exact norm_eq_zero.mp ((hm i).trans (Set.indicator_of_notMem
      (fun he => hi (hk i he)) _))
  intro i
  rw [hs,A.stationary ξ hz,← hu,hf]

/-! ## Core identities and explicit path quantifiers
These results are outside the dependency graphs of the two targets.
The two path formulations below follow directly from the targets. -/
open FourierTransform Set
open scoped InnerProductSpace

theorem BasisFor.splitting (f : H) (h : BasisFor f) : Splitting (core f) f := by
  refine ⟨(modulation_onb f).mpr h.norm_one, ?_, ?_⟩
  · intro k
    simpa only [system_eq, D_zero] using
      h.high_perp (i := (0,k)) (show (0:ℤ) ≤ 0 from le_rfl)
  · intro g
    rw [← D_perp_core, D_cancel', below_perp]
    constructor
    · intro hg
      exact ⟨(below_perp _ _ _).mpr (fun i hi => hg i (hi.trans zero_lt_one)), fun k => by
        simpa only [system_eq,D_zero] using hg (0,k) zero_lt_one⟩
    · rintro ⟨hg,hk⟩ ⟨j,k⟩ hj
      change j < 1 at hj
      by_cases hj' : j = 0
      · subst j
        rw [system_eq,D_zero,hk]
      exact (below_perp _ _ _).mp hg (j,k) (show j < 0 by omega)

theorem wavelet_integral (ψ : H) (h : ψ ∈ W) :
    (∫⁻ ξ, dimension ψ ξ ∂Fiber.base) = 1 := by
  have he := dimension_integral (𝓕 ψ)
  rw [fourierInv_fourier_eq] at he
  have hn := ((mem_W_iff ψ).mp h).onb.norm_eq_one (0,0)
  rw [system_eq,D_zero,M_zero] at hn
  rw [he, ← ofReal_norm, hn, ENNReal.ofReal_one, one_pow]

theorem wavelet_consistency (ψ : H) (h : ψ ∈ W) :
    ∀ᵐ ξ ∂volume,
      dimension ψ (ξ/2) + dimension ψ ((ξ+1)/2) = dimension ψ ξ + 1 := by
  let f := (𝓕 ψ : H)
  have he (ξ : ℝ) : dimension ψ ξ = ∑' k : ℤ, spectralSum f (ξ+k) := by
    simpa [f] using dimension_as_sum f ξ
  have hs (x : ℝ) : spectralSum f (x/2) = ‖f x‖ₑ ^ 2 + spectralSum f x := by
    unfold spectralSum
    rw [tsum_eq_zero_add' ENNReal.summable, zero_add, pow_one, mul_div_cancel₀ _ (by norm_num)]
    congr 1
    refine tsum_congr fun j => ?_
    rw [pow_succ (2:ℝ) (j+1), mul_assoc, mul_div_cancel₀ _ (by norm_num)]
  let e : ℤ ⊕ ℤ → ℤ := Sum.elim (fun k => 2*k) (fun k => 2*k+1)
  have hb : Function.Bijective e := by
    constructor
    · rintro (i|i) (j|j) <;> simp [e] <;> omega
    · intro k
      rcases le_or_gt (k % 2) 0 with hk|hk
      · exact ⟨Sum.inl (k/2), by change 2*(k/2) = k; omega⟩
      · exact ⟨Sum.inr (k/2), by change 2*(k/2)+1 = k; omega⟩
  apply Fiber.ae_cell_iff.mpr
  filter_upwards [((mem_W_iff ψ).mp h).norm_one,Fiber.fiberize_apply f] with x hx hf
  intro l
  let ξ := x + l
  have hn : (∑' k : ℤ, ‖f (ξ+k)‖ₑ ^ 2) = 1 := by
    rw [show (∑' k : ℤ, ‖f (ξ+k)‖ₑ ^ 2) = ∑' k : ℤ, ‖f (x+k)‖ₑ ^ 2 from
      Exchange.per_periodic (fun x => ‖f x‖ₑ ^ 2) x l]
    simp_rw [← hf]
    rw [← Fiber.enorm_sq, ← ofReal_norm, show ‖Fiber.fiberize f x‖ = 1 from hx,
      ENNReal.ofReal_one, one_pow]
  rw [he, he, he]
  calc
    _ = ∑' k : ℤ, spectralSum f ((ξ + k)/2) := by
      rw [← (Equiv.ofBijective e hb).tsum_eq (fun k : ℤ => spectralSum f ((ξ + k)/2)), Summable.tsum_sum ENNReal.summable ENNReal.summable]
      congr 1
      · refine tsum_congr fun k => ?_
        change spectralSum f (ξ/2+k) = spectralSum f ((ξ + ((2*k:ℤ):ℝ))/2)
        push_cast
        ring_nf
      · refine tsum_congr fun k => ?_
        change spectralSum f ((ξ+1)/2+k) = spectralSum f ((ξ + ((2*k+1:ℤ):ℝ))/2)
        push_cast
        ring_nf
    _ = _ := by simp_rw [hs]; rw [ENNReal.tsum_add, hn, add_comm]

theorem path_between {ψ φ : H} (hψ : ψ ∈ W) (hφ : φ ∈ W) :
    ∃ γ : Path ψ φ, ∀ t, γ t ∈ W :=
  connectivity.joinedIn _ hψ _ hφ

theorem path_between_equal_dimensions {ψ φ : H} (hψ : ψ ∈ W) (hφ : φ ∈ W)
    (he : dimension ψ =ᵐ[volume] dimension φ) :
    ∃ γ : Path ψ φ, ∀ t, γ t ∈ W ∧ dimension (γ t) =ᵐ[volume] dimension ψ := by
  have hp : ψ ∈ Wd (dimension ψ) := ⟨hψ, EventuallyEq.rfl⟩
  have hq : φ ∈ Wd (dimension ψ) := ⟨hφ, he.symm⟩
  exact (fixed_dimension_connectivity _ ⟨ψ,hp⟩).joinedIn _ hp _ hq

/-- For an orthonormal wavelet, indicator modulus forces both tilings.
Here the prescribed set itself is measurable. -/
theorem waveletSet_of_modulus {ψ : H} (hw : ψ ∈ W) {E : Set ℝ}
    (hE : MeasurableSet E) (hm : HasModulus (𝓕 ψ) E) : Exchange.IsWaveletSet E := by
  have hb := (mem_W_iff ψ).mp hw
  refine tile_of_translation_basis hb ⟨hE, ?_⟩ hm
  apply Fiber.ae_cell_iff.mpr
  filter_upwards [hb.norm_one, Fiber.fiberize_apply (𝓕 ψ), Fiber.ae_cell_iff.mp hm]
    with ξ hu hf hξ
  intro l
  rw [Exchange.per_periodic, Exchange.per]
  have h (k : ℤ) : Exchange.ind E (ξ + k) = ‖Fiber.fiberize (𝓕 ψ) ξ k‖ₑ ^ 2 := by
    rw [hf, ← ofReal_norm, hξ]
    by_cases hk : ξ + (k : ℝ) ∈ E <;> simp [Exchange.ind,hk]
  simp_rw [h]
  rw [← Fiber.enorm_sq, ← ofReal_norm, hu, ENNReal.ofReal_one, one_pow]

/-- Equivalence with the manuscript's definition of an MSF wavelet. -/
theorem msf_iff (ψ : H) :
    ψ ∈ MSF ↔ ψ ∈ W ∧ ∃ E, MeasurableSet E ∧ HasModulus (𝓕 ψ) E := by
  constructor
  · intro h
    obtain ⟨E,hE,hm⟩ := h
    exact ⟨wavelet_of_tile hE hm,E,hE.measurable,hm⟩
  · rintro ⟨hw,E,hE,hm⟩
    exact ⟨E,waveletSet_of_modulus hw hE hm,hm⟩

/-- A path in the original dimension class to a wavelet with no Fourier phase. -/
theorem path_to_indicator {ψ : H} (hw : ψ ∈ W) :
    ∃ (E : Set ℝ) (φ : H), Exchange.IsWaveletSet E ∧
      (⇑(𝓕 φ : H) =ᵐ[volume] E.indicator (fun _ => (1 : ℂ))) ∧
      JoinedIn (Wd (dimension ψ)) ψ φ := by
  obtain ⟨χ,⟨E,hE,hχ⟩,p⟩ := deformation hw
  have h := memLp_indicator_const (μ := volume) 2 hE.measurable.nullMeasurableSet
    (1 : ℂ) (Or.inr (show volume E ≠ ∞ by simp [volume_eq_one hE]))
  let φ : H := 𝓕⁻ (h.toLp _ : H)
  have he : ⇑(𝓕 φ : H) =ᵐ[volume] E.indicator (fun _ => (1 : ℂ)) := by
    unfold φ
    rw [fourier_fourierInv_eq]
    exact h.coeFn_toLp
  have hφ : HasModulus (𝓕 φ) E := by
    filter_upwards [he] with x hx
    by_cases hx' : x ∈ E <;> simp [hx,hx']
  have hc : SetPath (fun _ => E) := ⟨fun _ => hE, fun _ => by simp⟩
  have q := (joined_over_tiles (p := fun _ => E) (ψ := χ) (φ := φ) hc hχ hφ).2
    (dimension ψ) (fun _ => (dimension_of_modulus hχ).symm.trans p.target_mem.2)
  exact ⟨E,φ,hE,he,p.trans (q.mono inter_subset_right)⟩

end Wavelets

#print axioms Wavelets.Realizes.signal_constant
#print axioms Wavelets.BasisFor.splitting
#print axioms Wavelets.wavelet_integral
#print axioms Wavelets.wavelet_consistency
#print axioms Wavelets.path_between
#print axioms Wavelets.path_between_equal_dimensions
#print axioms Wavelets.waveletSet_of_modulus
#print axioms Wavelets.msf_iff
#print axioms Wavelets.path_to_indicator
