module

public import Wavelets.Averaging
public import Wavelets.Shannon
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral

/-!
## The spectral identity for a wavelet core

Use the averaging identity on indicators of translated measurable subsets
of the base cell. We first localize each test to a single dyadic Shannon
annulus. Uniqueness from integrals over measurable subsets then identifies
each diagonal entry almost everywhere on the base.
-/

@[expose] public section
noncomputable section

namespace Wavelets

open MeasureTheory Set Filter
open scoped ENNReal InnerProductSpace

variable {B : Set ℝ} {K : Submodule ℂ H} [K.HasOrthogonalProjection]
  {J : ℝ → Submodule ℂ Fiber.H} [∀ ξ, (J ξ).HasOrthogonalProjection]

private theorem cell_floor {x : ℝ} (hx : x ∈ Fiber.cell) (k : ℤ) :
    ⌊x + (k : ℝ) + 1/2⌋ = k := by
  obtain ⟨hl, hr⟩ := hx
  exact Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩

private theorem cell_shift_mem (hb : B ⊆ Fiber.cell) {ξ : ℝ} (hξ : ξ ∈ Fiber.cell)
    (j k : ℤ) : ξ + (j : ℝ) ∈ (fun x => x + (k : ℝ)) '' B ↔ ξ ∈ B ∧ j = k := by
  constructor
  · rintro ⟨x, hx, he⟩
    change x + (k : ℝ) = ξ + (j : ℝ) at he
    have hh := cell_floor (hb hx) k
    rw [he, cell_floor hξ j] at hh
    subst j
    exact ⟨(add_right_cancel he) ▸ hx, rfl⟩
  · rintro ⟨hx, rfl⟩
    exact ⟨ξ, hx, rfl⟩

/-- The indicator of B+k has the k-th coordinate vector over B and zero elsewhere. -/
theorem cell_test (hB : MeasurableSet B) (hb : B ⊆ Fiber.cell) (k : ℤ) :
    ∃ g : H, (∀ᵐ x ∂volume,
      ‖g x‖ = ((fun y => y + (k:ℝ)) '' B).indicator (fun _ => (1:ℝ)) x) ∧
      (∀ᵐ ξ ∂Fiber.base, Fiber.fiberize g ξ = B.indicator (fun _ => Fiber.axis k) ξ) := by
  let S := (fun x => x + (k : ℝ)) '' B
  have hS : MeasurableSet S :=
    (MeasurableEquiv.addRight (k : ℝ)).measurableEmbedding.measurableSet_image.mpr hB
  have hsub : S ⊆ Ico ((k : ℝ)-1/2) (k+1/2) := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨hl, hr⟩ := hb hx
    dsimp
    constructor <;> linarith
  have hfin : volume S ≠ ∞ :=
    ((measure_mono hsub).trans_lt (by rw [Real.volume_Ico]; exact ENNReal.ofReal_lt_top)).ne
  have hmem := memLp_indicator_const 2 hS.nullMeasurableSet (1 : ℂ) (Or.inr hfin)
  let g : H := hmem.toLp _
  have hrep : ⇑g =ᵐ[volume] S.indicator (fun _ => (1:ℂ)) := hmem.coeFn_toLp
  refine ⟨g, ?_, ?_⟩
  · filter_upwards [hrep] with x hx
    rw [hx]
    by_cases h : x ∈ S
    · rw [indicator_of_mem h, indicator_of_mem h, norm_one]
    · rw [indicator_of_notMem h, indicator_of_notMem h, norm_zero]
  · filter_upwards [Fiber.fiberize_apply g, Fiber.ae_cell_iff.mp hrep,
      ae_restrict_mem (μ := volume) (show MeasurableSet Fiber.cell from measurableSet_Ico)]
      with ξ hx he hξ
    apply lp.ext
    funext j
    rw [hx j, he j]
    have hm : ξ + (j:ℝ) ∈ S ↔ ξ ∈ B ∧ j = k := cell_shift_mem hb hξ j k
    by_cases h : ξ ∈ B
    · rw [indicator_of_mem h]
      by_cases hj : j = k
      · subst j
        rw [indicator_of_mem (hm.mpr ⟨h, rfl⟩), Fiber.axis_self]
      · rw [indicator_of_notMem (fun hh => hj (hm.mp hh).2), Fiber.axis_other hj]
    · rw [indicator_of_notMem (fun hh => h (hm.mp hh).1 : ξ + (j : ℝ) ∉ S),
        indicator_of_notMem h]
      rfl

theorem Projects.diag_measurable (hJ : Projects K J) (k : ℤ) :
    AEMeasurable (fun ξ => diag (J ξ) k) Fiber.base := by
  obtain ⟨g, _, hfg⟩ := cell_test (B := Fiber.cell) measurableSet_Ico (Subset.refl _) k
  let y := Fiber.fiberize (K.starProjection g)
  refine (((Lp.stronglyMeasurable y).enorm.pow_const 2).aemeasurable).congr ?_
  filter_upwards [hJ g, hfg, ae_restrict_mem (μ := volume)
    (show MeasurableSet Fiber.cell from measurableSet_Ico)] with ξ hp hg hξ
  change ‖Fiber.fiberize (K.starProjection g) ξ‖ₑ ^ 2 = _
  rw [hp, hg, indicator_of_mem hξ]
  rfl

theorem fiber_energy (v : H) :
    ‖v‖ₑ ^ 2 = ∫⁻ ξ, ‖Fiber.fiberize v ξ‖ₑ ^ 2 ∂Fiber.base := by
  rw [← Fiber.fiberize.enorm_map v, Lp.enorm_def]
  simpa using eLpNorm_nnreal_pow_eq_lintegral (p := 2) two_ne_zero
    (Lp.aestronglyMeasurable (Fiber.fiberize v))

theorem Projects.diag_test (hJ : Projects K J) (k : ℤ) (hB : MeasurableSet B) {g : H}
    (hg : ∀ᵐ ξ ∂Fiber.base, Fiber.fiberize g ξ = B.indicator (fun _ => Fiber.axis k) ξ) :
    ‖K.starProjection g‖ₑ ^ 2 = ∫⁻ ξ in B, diag (J ξ) k ∂Fiber.base := by
  rw [fiber_energy, ← lintegral_indicator hB]
  apply lintegral_congr_ae
  filter_upwards [hJ g, hg] with ξ h hx
  rw [h, hx]
  by_cases hξ : ξ ∈ B <;> simp [hξ, diag]

theorem measurable_spectralSum (f : H) : Measurable (spectralSum f) :=
  Measurable.tsum fun _ => ((Lp.stronglyMeasurable f).measurable.comp
    (measurable_const.mul measurable_id)).enorm.pow_const _

/-- The nonzero points of a single dyadic annulus have disjoint positive dilates. -/
theorem annulus_disjoint {S : Set ℝ} (n : ℤ) (hs : ∀ x ∈ S, (2:ℝ)^n*x ∈ shannon) :
    Pairwise (fun i j : ℕ => Disjoint (Exchange.scale i S) (Exchange.scale j S)) := by
  have hx {i : ℕ} {x : ℝ} (h : x ∈ Exchange.scale i S) :
      (2:ℝ)^(n-(i:ℤ))*x ∈ shannon := by
    obtain ⟨y, hy, rfl⟩ := h
    change (2:ℝ)^(n-(i:ℤ))*(2^i*y) ∈ shannon
    rw [zpow_sub₀ (two_ne_zero : (2 : ℝ) ≠ 0), zpow_natCast,
      ← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero _ two_ne_zero)]
    exact hs y hy
  intro i j hij
  refine disjoint_left.mpr fun x hi hj => ?_
  have hne : x ≠ 0 := by
    intro he
    have h := hx hi
    rw [he, mul_zero] at h
    norm_num [shannon] at h
  have h := (shannon_dilation hne).unique (hx hi) (hx hj)
  omega

/-- Integrate the diagonal over an arbitrary set in a cell whose translate
falls in one dyadic Shannon annulus. -/
theorem diag_integral {f : H} (hJ : Projects (core f) J)
    (hen : ∀ g, lowEnergy f g = ‖(core f).starProjection g‖ₑ ^ 2)
    (hi : ∀ g l, lowEnergy f (modulate l g) = lowEnergy f g)
    (k n : ℤ) (hB : MeasurableSet B) (hb : B ⊆ Fiber.cell)
    (hs : ∀ ξ ∈ B, (2:ℝ)^n*(ξ + (k:ℝ)) ∈ shannon) :
    (∫⁻ ξ in B, diag (J ξ) k ∂Fiber.base) =
      ∫⁻ ξ in B, spectralSum f (ξ + (k:ℝ)) ∂Fiber.base := by
  let S := (fun x => x + (k : ℝ)) '' B
  have he : MeasurableEmbedding (fun x : ℝ => x + (k : ℝ)) :=
    (MeasurableEquiv.addRight (k : ℝ)).measurableEmbedding
  have hS : MeasurableSet S := he.measurableSet_image.mpr hB
  have hc : ∀ x ∈ S, x - (k:ℝ) ∈ Fiber.cell := by
    rintro _ ⟨x, hx, rfl⟩
    simpa using hb hx
  have hd : ∀ x ∈ S, (2:ℝ)^n*x ∈ shannon := by
    rintro _ ⟨x, hx, rfl⟩
    exact hs x hx
  obtain ⟨g, hg, hfg⟩ := cell_test hB hb k
  rw [← hJ.diag_test k hB hfg, ← hen, Exchange.averaging f g hS k hc
    (annulus_disjoint n hd) hg (hi g)]
  unfold Fiber.base
  rw [Measure.restrict_restrict_of_subset hb]
  exact ((measurePreserving_add_right volume (k : ℝ)).setLIntegral_comp_emb he
    (spectralSum f) B).symm

/-- The diagonal of the core projection is the spectral sum, simultaneously
for all lattice coordinates on a common conull subset of the base cell. -/
theorem spectral_identity {f : H} {J : ℝ → Submodule ℂ Fiber.H}
    [∀ ξ, (J ξ).HasOrthogonalProjection] (hJ : Projects (core f) J)
    (hen : ∀ g, lowEnergy f g = ‖(core f).starProjection g‖ₑ ^ 2)
    (hi : ∀ g l, lowEnergy f (modulate l g) = lowEnergy f g) :
    ∀ᵐ ξ ∂Fiber.base, ∀ k : ℤ, diag (J ξ) k = spectralSum f (ξ + (k:ℝ)) := by
  refine ae_all_iff.mpr fun k => ?_
  let R (n : ℤ) := Fiber.cell ∩ {ξ : ℝ | (2:ℝ)^n * (ξ + (k:ℝ)) ∈ shannon}
  have hm (n : ℤ) : MeasurableSet (R n) :=
    measurableSet_Ico.inter (shannon_isWaveletSet.measurable.preimage
      (measurable_const.mul (measurable_id.add_const _)))
  have he (n : ℤ) : ∀ᵐ ξ ∂Fiber.base, ξ ∈ R n →
      diag (J ξ) k = spectralSum f (ξ + (k:ℝ)) := by
    apply (ae_restrict_iff' (hm n)).mp
    refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite₀
      (hJ.diag_measurable k).restrict
      ((measurable_spectralSum f).comp (measurable_id.add_const (k:ℝ))).aemeasurable ?_
    intro A ha _
    rw [Measure.restrict_restrict ha]
    exact diag_integral hJ hen hi k n (ha.inter (hm n)) (fun _ hx => hx.2.1) (fun _ hx => hx.2.2)
  have hc := (measurePreserving_add_right volume (k : ℝ)).quasiMeasurePreserving.ae
    shannon_isWaveletSet.unique_dilation
  filter_upwards [ae_all_iff.mpr he, ae_restrict_of_ae hc,
    ae_restrict_mem (μ := volume) (show MeasurableSet Fiber.cell from measurableSet_Ico)]
    with ξ hx hy hξ
  obtain ⟨n, hn, _⟩ := hy
  exact hx n ⟨hξ, hn⟩

end Wavelets
