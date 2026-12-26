module

public import Wavelets.Bridge
public import Wavelets.Operators
public import Wavelets.FiniteData

/-!
# The wavelet-set endpoint

A measurable unit section occupying one coordinate per translation class
synthesizes to a function whose Fourier modulus is an indicator. When it
is a wavelet, orthogonality across scales and completeness give the other
tiling. This proves the required direction of the characterization used
at the end of Section 4.
-/

@[expose] public section

noncomputable section
namespace Wavelets

open Filter Topology MeasureTheory Submodule Set Exchange
open scoped ENNReal NNReal lp InnerProductSpace FourierTransform

variable {E : Set ℝ} {f : H}

/-- One-scale completeness and orthogonality to every other scale forbid
a second representative in the same dyadic orbit. -/
theorem dyadic_avoids (hb : BasisFor f) (hE : IsTranslationTile E)
    (hf : HasModulus f E) {j : ℤ} (hj : j ≠ 0) :
    ∀ᵐ x ∂volume, x ∈ E → (2:ℝ)^j*x ∉ E := by
  obtain ⟨b,he⟩ := hb
  have ho : ∀ k, inner ℂ (M k f) (D (-j) f) = 0 := by
    intro k
    have hh := b.orthonormal.2 (show (0,k) ≠ (-j,0) from
      fun h => hj (by have := congrArg Prod.fst h; simp at this; exact this))
    simpa [he,system_eq] using hh
  have hu := (one_scale_of_translates hE hf (fun n => M n f)
    (fun n => modulate_apply n f)).2 _ ho
  filter_upwards [hu, D_apply (-j) f, (qmp (show (2:ℝ)^j ≠ 0 by positivity)).ae hf]
    with x hx hd hn
  intro h hx'
  rw [Set.indicator_of_mem hx'] at hn
  have hz := hx h
  rw [hd, neg_neg, smul_eq_zero] at hz
  rcases hz with hzero | hzero
  · exact (show 0 < Real.sqrt ((2:ℝ)^j) by positivity).ne' hzero
  · simp [hzero] at hn

/-- A positive-measure uncovered region would provide, after truncation,
a nonzero vector orthogonal to the entire Hilbert basis. -/
theorem dyadic_covers (hb : BasisFor f) (hm : MeasurableSet E) (hf : HasModulus f E) :
    ∀ᵐ x ∂volume, ∃ j : ℤ, (2:ℝ)^j*x ∈ E := by
  obtain ⟨b, he⟩ := hb
  let U := ⋃ j : ℤ, (fun x : ℝ => (2:ℝ)^j*x) ⁻¹' E
  have hU : MeasurableSet U :=
    MeasurableSet.iUnion fun j => hm.preimage (measurable_const.mul measurable_id)
  have hevery (n : ℕ) : ∀ᵐ x ∂volume, x ∈ Icc (-(n:ℝ)) n → x ∈ U := by
    let B := Icc (-(n:ℝ)) n \ U
    have hB : MeasurableSet B := measurableSet_Icc.diff hU
    have hfin : volume B ≠ ∞ := ((measure_mono sdiff_subset).trans_lt measure_Icc_lt_top).ne
    let g : H := indicatorConstLp 2 hB hfin (1 : ℂ)
    have hg : ⇑g =ᵐ[volume] B.indicator (fun _ => (1 : ℂ)) := indicatorConstLp_coeFn
    have hz : g = 0 := by
      apply b.repr.injective
      apply lp.ext
      funext i
      obtain ⟨j,k⟩ := i
      rw [map_zero, lp.coeFn_zero, Pi.zero_apply, HilbertBasis.repr_apply_apply, he,
        system_eq, L2.inner_def]
      apply integral_eq_zero_of_ae
      have ha : (2:ℝ)^(-j) ≠ 0 := by positivity
      filter_upwards [hg, D_apply j (M k f), (qmp ha).ae (modulate_apply k f),
        (qmp ha).ae hf] with x hx hd hk hmod
      by_cases h : x ∈ B
      · have ho : (2:ℝ)^(-j)*x ∉ E := fun hmem => h.2 (Set.mem_iUnion.mpr ⟨-j,hmem⟩)
        rw [indicator_of_notMem ho, norm_eq_zero] at hmod
        rw [hd, M_apply, hk, hmod, mul_zero, smul_zero, inner_zero_left, Pi.zero_apply]
      · rw [hx, indicator_of_notMem h, inner_zero_right, Pi.zero_apply]
    rw [hz] at hg
    filter_upwards [hg, Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)] with x hx hzero
    intro hi
    by_contra ho
    have hxB : x ∈ B := ⟨hi,ho⟩
    rw [hzero, indicator_of_mem hxB, Pi.zero_apply] at hx
    exact zero_ne_one hx
  filter_upwards [ae_all_iff.mpr hevery] with x hx
  obtain ⟨n, hn⟩ := exists_nat_ge |x|
  exact Set.mem_iUnion.mp (hx n (abs_le.mp hn))

theorem tile_of_translation_basis (hb : BasisFor f) (hE : IsTranslationTile E)
    (hf : HasModulus f E) : IsWaveletSet E := by
  refine ⟨hE.measurable,hE.translates,?_⟩
  have hd (i j : ℤ) : ∀ᵐ x ∂volume,
      (2:ℝ)^i*x ∈ E → j ≠ i → (2:ℝ)^j*x ∉ E := by
    by_cases h : j = i
    · simp [h]
    have ha := (qmp (show (2:ℝ)^i ≠ 0 by positivity)).ae
      (dyadic_avoids hb hE hf (sub_ne_zero.mpr h))
    filter_upwards [ha] with x hx
    intro hm _
    have ho := hx hm
    rwa [← mul_assoc, ← zpow_add₀ (by norm_num : (2:ℝ) ≠ 0), sub_add_cancel] at ho
  filter_upwards [dyadic_covers hb hE.measurable hf,
    ae_all_iff.mpr fun i => ae_all_iff.mpr (hd i)] with x hx h
  obtain ⟨i,hi⟩ := hx
  unfold dyadic ind
  rw [tsum_eq_single i (fun j hj => indicator_of_notMem (h i j hi hj) _), indicator_of_mem hi]

namespace Fiber.Field

variable (A : Field ℝ)

def endSet : Set ℝ := {x | ‖(𝓕 (A.signal 1) : Wavelets.H) x‖ = 1}

theorem endSet_measurable : MeasurableSet A.endSet :=
  measurableSet_eq_fun (Lp.stronglyMeasurable _).measurable.norm measurable_const

theorem endSet_translation : IsTranslationTile A.endSet := by
  refine ⟨A.endSet_measurable, ae_cell_iff.mpr ?_⟩
  filter_upwards [A.signal_end] with ξ h
  intro k
  have he (j : ℤ) : ξ + (k : ℝ) + j ∈ A.endSet ↔ A.label ξ = k + j := by
    change ‖(𝓕 (A.signal 1) : Wavelets.H) (ξ + k + j)‖ = 1 ↔ _
    rw [add_assoc, ← Int.cast_add, h]
    split <;> simp_all only [phase_norm, norm_zero, zero_ne_one]
  unfold per ind
  rw [tsum_eq_single (A.label ξ - k)]
  · exact indicator_of_mem ((he _).mpr (by abel)) _
  · intro j hj
    exact indicator_of_notMem (fun hm => hj (by rw [(he j).mp hm]; abel)) _

theorem endSet_modulus : HasModulus (𝓕 (A.signal 1)) A.endSet := by
  apply ae_cell_iff.mpr
  filter_upwards [A.signal_end] with ξ h
  intro k
  by_cases hm : ξ + k ∈ A.endSet
  · rw [indicator_of_mem hm]
    exact hm
  · rw [indicator_of_notMem hm, h]
    split
    next he =>
      exact (hm (show ‖(𝓕 (A.signal 1) : Wavelets.H) (ξ + k)‖ = 1 by
        rw [h, ite_eq_left he, phase_norm])).elim
    · exact norm_zero

theorem signal_msf (hw : A.signal 1 ∈ W) : A.signal 1 ∈ MSF :=
  ⟨A.endSet, tile_of_translation_basis ((mem_W_iff _).mp hw)
    A.endSet_translation A.endSet_modulus, A.endSet_modulus⟩

end Fiber.Field
end Wavelets
