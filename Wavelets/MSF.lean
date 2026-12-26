module

public import Wavelets.ExchangeDefs
public import Wavelets.PhaseDefs
public import Mathlib.Analysis.Fourier.AddCircle

/-! # The translation basis of a wavelet set

The translation tiling identifies almost every point of the set with its class in
the additive circle. The inverse used below is an explicit periodization. Transporting
mathlib's Fourier basis gives both orthonormality and completeness on the set.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal ComplexConjugate Pointwise

namespace Wavelets

open Exchange

variable {E : Set ℝ}

/-- The nonnegative extended indicator sum is one only when there is a unique hit. -/
theorem unique_hit_of_sum_eq_one (p : ℤ → ℝ)
    (h : ∑' i, ind E (p i) = 1) : ∃! k, p k ∈ E := by
  have hex : ∃ k, p k ∈ E := by
    by_contra! hnone
    have hz : ∑' i, ind E (p i) = 0 :=
      ENNReal.tsum_eq_zero.mpr fun i => indicator_of_notMem (hnone i) _
    exact zero_ne_one (hz.symm.trans h)
  obtain ⟨k, hk⟩ := hex
  refine ⟨k, hk, fun i hi => ?_⟩
  by_contra hne
  have hsum := ENNReal.sum_le_tsum (f := fun j => ind E (p j)) {i,k}
  rw [h, Finset.sum_pair hne] at hsum
  have hlt : (1 : ℝ≥0∞) < 1 + 1 := by norm_num
  exact hlt.not_ge (by simpa [ind, hi, hk] using hsum)

/-- The one-scale argument uses only the integer tiling. -/
structure IsTranslationTile (E : Set ℝ) : Prop where
  measurable : MeasurableSet E
  translates : ∀ᵐ x ∂volume, per (ind E) x = 1

namespace MSF

local notation "Γ" => (AddSubgroup.op (AddSubgroup.zmultiples (1 : ℝ)))

/-- On the translation side a translation tile is a fundamental domain modulo one.
The opposite group is the action convention used for right translations in mathlib. -/
theorem fundamental (hE : IsTranslationTile E) : IsAddFundamentalDomain Γ E volume := by
  have h : ∀ᵐ x ∂volume, ∃! g : Γ, g +ᵥ x ∈ E := by
    filter_upwards [hE.translates] with x hx
    have hb : Function.Bijective (Set.codRestrict (fun n : ℤ => n • (1 : ℝ))
        (AddSubgroup.zmultiples (1 : ℝ)) (fun n => ⟨n, rfl⟩)) :=
      (Equiv.ofInjective (fun n : ℤ => n • (1 : ℝ))
        (zsmul_left_strictMono zero_lt_one).injective).bijective
    refine (AddSubgroup.equivOp _).bijective.comp hb |>.existsUnique_iff.2 ?_
    simpa [zsmul_eq_mul] using! unique_hit_of_sum_eq_one (fun i => x + (i : ℝ)) hx
  refine ⟨hE.measurable.nullMeasurableSet, h.mono fun _ hx => hx.exists, ?_⟩
  intro a b hab
  change volume ((a +ᵥ E) ∩ (b +ᵥ E)) = 0
  apply measure_mono_null _ (ae_iff.mp h)
  intro x hx
  exact fun hu => hab (neg_injective (hu.unique
    (mem_vadd_set_iff_neg_vadd_mem.mp hx.1) (mem_vadd_set_iff_neg_vadd_mem.mp hx.2)))

/-- Reduction modulo one preserves measure on the tile. -/
theorem projection (hE : IsTranslationTile E) :
    MeasurePreserving ((↑) : ℝ → UnitAddCircle) (volume.restrict E) AddCircle.haarAddCircle := by
  have hv : (volume : Measure UnitAddCircle) = AddCircle.haarAddCircle := by
    rw [AddCircle.volume_eq_smul_haarAddCircle]
    simp
  rw [← hv]
  exact measurePreserving_quotientAddGroup_mk_of_AddQuotientMeasureEqMeasurePreimage
    volume (fundamental hE) volume

/-- Periodizing the identity restricted to the tile picks its unique element in the
given coset, almost everywhere. -/
theorem section_exists (hE : IsTranslationTile E) :
    ∃ r : UnitAddCircle → ℝ, Measurable r ∧ ∀ᵐ x : ℝ ∂volume.restrict E, r (x : UnitAddCircle) = x := by
  let R : ℝ → ℝ := fun x => ∑' k : ℤ, E.indicator id (x + (k : ℝ))
  have hp : Function.Periodic R 1 := by
    intro x
    unfold R
    rw [← (Equiv.addLeft (1 : ℤ)).tsum_eq (fun k => E.indicator id (x + (k : ℝ)))]
    simp [add_assoc]
  refine ⟨hp.lift, ?_, ?_⟩
  · have hm : Measurable R := Measurable.tsum (f := fun (k : ℤ) (x : ℝ) =>
        E.indicator id (x + (k : ℝ))) fun k =>
      (measurable_id.indicator hE.measurable).comp (measurable_id.add_const _)
    exact QuotientAddGroup.measurable_from_quotient.mpr hm
  · filter_upwards [ae_restrict_mem hE.measurable, ae_restrict_of_ae hE.translates] with x hx hx'
    rw [hp.lift_coe]
    have hu := unique_hit_of_sum_eq_one (fun i => x + (i : ℝ)) hx'
    unfold R
    rw [tsum_eq_single (0 : ℤ)]
    · simp [hx]
    · intro k hk
      apply indicator_of_notMem
      intro h
      exact hk (hu.unique h (by simpa using hx))

end MSF

/-- The measure-one normalization follows from the integer-translation tiling. -/
theorem volume_eq_one (hE : IsWaveletSet E) : volume E = 1 := by
  simpa using (MSF.projection (E := E) ⟨hE.measurable,hE.translates⟩).measure_preimage (s := univ) nullMeasurableSet_univ

namespace MSF

local notation "H" => Lp ℂ 2 (volume : Measure ℝ)
local notation "K" => Lp ℂ 2 (@AddCircle.haarAddCircle (1 : ℝ) _)

variable {f g : H}

/-- Removing the phase on the tile, then passing to the quotient. -/
theorem descend (hE : IsTranslationTile E) (hf : HasModulus f E) (g : H) :
    ∃ G : K, ∀ᵐ x : ℝ ∂volume.restrict E, G (x : UnitAddCircle) = g x * conj (f x) := by
  obtain ⟨r, hr, hrr⟩ := section_exists hE
  let F : UnitAddCircle → ℂ := fun z => g (r z) * conj (f (r z))
  have hm : Measurable F :=
    ((Lp.stronglyMeasurable g).measurable.comp hr).mul
      (continuous_star.measurable.comp ((Lp.stronglyMeasurable f).measurable.comp hr))
  have he : ∀ᵐ x : ℝ ∂volume.restrict E, F x = g x * conj (f x) := by
    filter_upwards [hrr] with x hx
    simp [F, hx]
  have hmF : MemLp F 2 AddCircle.haarAddCircle := by
    rw [← (projection hE).map_eq]
    refine (memLp_map_measure_iff hm.aestronglyMeasurable
      (projection hE).measurable.aemeasurable).mpr ?_
    apply ((Lp.memLp g).restrict E).of_le (hm.comp (projection hE).measurable).aestronglyMeasurable
    filter_upwards [he, ae_restrict_mem hE.measurable, ae_restrict_of_ae hf] with x hx hxE hxF
    simp [hx, hxF, hxE]
  refine ⟨hmF.toLp F, ?_⟩
  filter_upwards [(projection hE).quasiMeasurePreserving.ae hmF.coeFn_toLp, he] with x hx hx'
  exact hx.trans hx'

theorem inner_eq (hE : IsTranslationTile E) (hf : HasModulus f E) {u : H} {n : ℤ}
    (hu : ∀ᵐ x ∂volume, u x = fourier n (x : UnitAddCircle) * f x)
    {G : K} (hG : ∀ᵐ x : ℝ ∂volume.restrict E, G (x : UnitAddCircle) = g x * conj (f x)) :
    inner ℂ u g = inner ℂ (fourierLp 2 n) G := by
  have hh : ∀ᵐ x : ℝ ∂volume.restrict E,
      @fourierLp (1 : ℝ) _ 2 _ n (x : UnitAddCircle) = fourier n (x : UnitAddCircle) :=
    (projection hE).quasiMeasurePreserving.ae (coeFn_fourierLp 2 n)
  rw [L2.inner_def, L2.inner_def]
  let F : UnitAddCircle → ℂ := fun y => inner ℂ (fourierLp 2 n y) (G y)
  have he : ∫ y, F y ∂AddCircle.haarAddCircle = ∫ x in E, F (x : UnitAddCircle) := by
    rw [← (projection hE).map_eq]
    exact integral_map (projection hE).measurable.aemeasurable
      (((Lp.stronglyMeasurable (fourierLp 2 n)).inner (Lp.stronglyMeasurable G)).aestronglyMeasurable)
  rw [he, ← integral_indicator hE.measurable]
  apply integral_congr_ae
  filter_upwards [hu, hf, (ae_restrict_iff' hE.measurable).mp hh,
    (ae_restrict_iff' hE.measurable).mp hG] with x hx hfx hnx hGx
  by_cases hxE : x ∈ E
  · rw [indicator_of_mem hxE, hx]
    dsimp only [F]
    rw [hnx hxE, hGx hxE, RCLike.inner_apply, RCLike.inner_apply, map_mul]
    ring
  · rw [indicator_of_notMem hxE, norm_eq_zero] at hfx
    rw [indicator_of_notMem hxE, hx, hfx, mul_zero, inner_zero_left]

end MSF

/-- Integer modulations of a frequency-side MSF function give a complete orthonormal
system on its tile. Completeness is expressed in the ambient L² space by vanishing
almost everywhere on the tile of any function orthogonal to the system. -/
theorem one_scale_of_translates (hE : IsTranslationTile E) {f : Lp ℂ 2 (volume : Measure ℝ)}
    (hf : HasModulus f E) (u : ℤ → Lp ℂ 2 (volume : Measure ℝ))
    (hu : ∀ k, ∀ᵐ x ∂volume, u k x = fourier (-k) (x : AddCircle (1 : ℝ)) * f x) :
    Orthonormal ℂ u ∧ ∀ g : Lp ℂ 2 (volume : Measure ℝ), (∀ k, inner ℂ (u k) g = 0) →
      ∀ᵐ x ∂volume, x ∈ E → g x = 0 := by
  constructor
  · rw [orthonormal_iff_ite]
    intro i j
    have hj : ∀ᵐ x : ℝ ∂volume.restrict E,
        @fourierLp (1 : ℝ) _ 2 _ (-j) (x : UnitAddCircle) = u j x * conj (f x) := by
      filter_upwards [ae_restrict_mem hE.measurable, ae_restrict_of_ae hf,
        ae_restrict_of_ae (hu j), (MSF.projection hE).quasiMeasurePreserving.ae
          (coeFn_fourierLp 2 (-j))] with x hx hfx hux hqx
      rw [hqx, hux, mul_assoc, Complex.mul_conj', hfx, indicator_of_mem hx]
      simp
    rw [MSF.inner_eq hE hf (hu i) hj, orthonormal_iff_ite.mp orthonormal_fourier]
    simp
  · intro g hg
    obtain ⟨G, hG⟩ := MSF.descend hE hf g
    have hz : G = 0 := by
      apply (@fourierBasis (1 : ℝ) _).repr.injective
      ext k
      rw [HilbertBasis.repr_apply_apply, coe_fourierBasis, map_zero]
      have h := hg (-k)
      rw [MSF.inner_eq hE hf (hu (-k)) hG, neg_neg] at h
      exact h
    rw [hz] at hG
    apply (ae_restrict_iff' hE.measurable).mp
    filter_upwards [hG, ae_restrict_mem hE.measurable, ae_restrict_of_ae hf,
      (MSF.projection hE).quasiMeasurePreserving.ae
        (Lp.coeFn_zero ℂ 2 AddCircle.haarAddCircle)] with x hx hxE hfx hzero
    have hh := congrArg norm (hx.symm.trans hzero)
    rw [norm_mul, RCLike.norm_conj, hfx, indicator_of_mem hxE, mul_one, Pi.zero_apply,
      norm_zero, norm_eq_zero] at hh
    exact hh

/-- Specialization to simultaneous tiles. -/
theorem msf_one_scale (hE : IsWaveletSet E) {f : Lp ℂ 2 (volume : Measure ℝ)}
    (hf : HasModulus f E) (u : ℤ → Lp ℂ 2 (volume : Measure ℝ))
    (hu : ∀ k, ∀ᵐ x ∂volume, u k x = fourier (-k) (x : AddCircle (1 : ℝ)) * f x) :
    Orthonormal ℂ u ∧ ∀ g : Lp ℂ 2 (volume : Measure ℝ), (∀ k, inner ℂ (u k) g = 0) →
      ∀ᵐ x ∂volume, x ∈ E → g x = 0 :=
  one_scale_of_translates ⟨hE.measurable,hE.translates⟩ hf u hu

end Wavelets
