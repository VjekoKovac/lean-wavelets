module

public import Wavelets.ExchangeCore
public import Wavelets.ReductionOrbit
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! # Exact representatives on a common conull set

A single invariant conull set suffices for all integer shifts and dyadic
dilations in the orbit argument. We take the countable intersection over
affine maps with dyadic slope and rational intercept. This also allows the
same construction to remove exceptional sets later in the proof.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal symmDiff unitInterval Topology

namespace Wavelets.Exchange.Reduction

variable {E F A : Set ℝ}

/-- The invariant part of a conull set used throughout the reduction. -/
def good (A : Set ℝ) := {x : ℝ | ∀ i : ℤ, ∀ q : ℚ, 2 ^ i * x + q ∈ A}

theorem measurable_good (h : MeasurableSet A) : MeasurableSet (good A) := by
  simp only [good, ofPred_forall]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun q =>
    h.preimage ((measurable_const.mul measurable_id).add_const _)

theorem ae_good (h : ∀ᵐ x ∂volume, x ∈ A) : ∀ᵐ x ∂volume, x ∈ good A := by
  refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun q => ?_
  exact ((measurePreserving_add_right volume (q : ℝ)).quasiMeasurePreserving.comp
    (Measure.quasiMeasurePreserving_smul volume
      (show (2 : ℝ) ^ i ≠ 0 by positivity))).ae h

theorem good_subset : good A ⊆ A := by
  intro x hx
  simpa using hx 0 0

theorem good_add {x : ℝ} (hx : x ∈ good A) (k : ℤ) : x + k ∈ good A := by
  intro i q
  have h := hx i ((2:ℚ) ^ i * k + q)
  push_cast at h
  rwa [mul_add, add_assoc]

theorem good_mul {x : ℝ} (hx : x ∈ good A) (k : ℤ) : 2 ^ k * x ∈ good A := by
  intro i q
  have h := hx (i+k) q
  rwa [zpow_add₀ (by norm_num : (2:ℝ) ≠ 0), mul_assoc] at h

def raw (E F : Set ℝ) := {x | (per (ind E) x = 1 ∧ dyadic (ind E) x = 1) ∧
  (per (ind F) x = 1 ∧ dyadic (ind F) x = 1)}

abbrev C (E F : Set ℝ) := good (raw E F)

theorem measurable_C (hE : IsWaveletSet E) (hF : IsWaveletSet F) : MeasurableSet (C E F) := by
  have hm {B : Set ℝ} (hB : IsWaveletSet B) : Measurable (dyadic (ind B)) :=
    Measurable.tsum (f := fun (i : ℤ) (x : ℝ) => ind B (2 ^ i * x)) fun i =>
      (measurable_const.indicator hB.measurable).comp (measurable_const.mul measurable_id)
  exact measurable_good (((measurableSet_eq_fun (measurable_per hE.measurable) measurable_const).inter
    (measurableSet_eq_fun (hm hE) measurable_const)).inter
    ((measurableSet_eq_fun (measurable_per hF.measurable) measurable_const).inter
    (measurableSet_eq_fun (hm hF) measurable_const)))

theorem ae_C (hE : IsWaveletSet E) (hF : IsWaveletSet F) : ∀ᵐ x ∂volume, x ∈ C E F :=
  ae_good ((hE.translates.and hE.dilates).and (hF.translates.and hF.dilates))

theorem trE {x : ℝ} (h : x ∈ C E F) : ∃! k : ℤ, x + (k : ℝ) ∈ E :=
  (one_iff_unique _).mp (good_subset h).1.1

theorem dyE {x : ℝ} (h : x ∈ C E F) : ∃! k : ℤ, (2:ℝ) ^ k * x ∈ E :=
  (one_iff_unique _).mp (good_subset h).1.2

theorem trF {x : ℝ} (h : x ∈ C E F) : ∃! k : ℤ, x + (k : ℝ) ∈ F :=
  (one_iff_unique _).mp (good_subset h).2.1

theorem dyF {x : ℝ} (h : x ∈ C E F) : ∃! k : ℤ, (2:ℝ) ^ k * x ∈ F :=
  (one_iff_unique _).mp (good_subset h).2.2

theorem selector (hA : MeasurableSet A) (P : ℤ → Set ℝ) (hm : ∀ k, MeasurableSet (P k))
    (h : ∀ x ∈ A, ∃! k, x ∈ P k) :
    ∃ j : ℝ → ℤ, Measurable j ∧ (∀ x ∈ A, x ∈ P (j x)) ∧ ∀ x ∉ A, j x = 0 := by
  classical
  let j := fun x => if hx : x ∈ A then (h x hx).exists.choose else (0 : ℤ)
  have he : ∀ x ∈ A, x ∈ P (j x) := fun x hx => by
    simpa [j, hx] using (h x hx).exists.choose_spec
  have hz : ∀ x ∉ A, j x = 0 := fun x hx => by simp [j,hx]
  refine ⟨j, measurable_to_countable fun y => ?_, he, hz⟩
  have hp : j ⁻¹' {j y} = (A ∩ P (j y)) ∪ (Aᶜ ∩ (fun _ => (0 : ℤ)) ⁻¹' {j y}) := by
    ext x
    by_cases hx : x ∈ A
    · simp [hx]
      exact ⟨fun hxy => hxy ▸ he x hx, fun hxy => (h x hx).unique (he x hx) hxy⟩
    · simp [hx,hz x hx]
  rw [hp]
  exact (hA.inter (hm _)).union (hA.compl.inter ((measurableSet_singleton _).preimage measurable_const))

theorem dy_bij {j : ℝ → ℤ} (hj : ∀ x ∈ E ∩ C E F, 2 ^ j x * x ∈ F) :
    BijOn (fun x => 2 ^ j x * x) (E ∩ C E F) (F ∩ C E F) := by
  refine ⟨fun x hx => ⟨hj x hx, good_mul hx.2 _⟩, ?_, ?_⟩
  · intro x hx y hy he
    have hu := dyE (good_mul hx.2 (j x))
    have h₁ : 2 ^ (-j x) * ((2:ℝ) ^ j x * x) = x := by
      rw [zpow_neg, inv_mul_cancel_left₀ (by positivity)]
    have h₂ : 2 ^ (-j y) * ((2:ℝ) ^ j x * x) = y := by
      change 2 ^ j x * x = 2 ^ j y * y at he
      rw [he, zpow_neg, inv_mul_cancel_left₀ (by positivity)]
    have hk := hu.unique (y₁ := -j x) (y₂ := -j y) (h₁.symm ▸ hx.1) (h₂.symm ▸ hy.1)
    rw [hk] at h₁
    exact h₁.symm.trans h₂
  · intro y hy
    obtain ⟨k,hk⟩ := (dyE hy.2).exists
    have hx : 2 ^ k * y ∈ E ∩ C E F := ⟨hk,good_mul hy.2 k⟩
    have he : (2:ℝ) ^ (-k) * (2 ^ k * y) = y := by
      rw [zpow_neg, inv_mul_cancel_left₀ (by positivity)]
    have hjk := (dyF hx.2).unique (hj _ hx) (y₂ := -k) (he.symm ▸ hy.1)
    exact ⟨_, hx, by dsimp only; rw [hjk, he]⟩

theorem tr_bij {k : ℝ → ℤ} (hk : ∀ x ∈ F ∩ C E F, x + (k x : ℝ) ∈ E) :
    BijOn (fun x => x + (k x : ℝ)) (F ∩ C E F) (E ∩ C E F) := by
  refine ⟨fun x hx => ⟨hk x hx, good_add hx.2 _⟩, ?_, ?_⟩
  · intro x hx y hy he
    have hu := trF (good_add hx.2 (k x))
    have h₁ : x + k x + ((-k x : ℤ) : ℝ) = x := by simp
    have h₂ : x + k x + ((-k y : ℤ) : ℝ) = y := by
      change x + k x = y + k y at he
      rw [he]; simp
    have hl := hu.unique (y₁ := -k x) (y₂ := -k y) (h₁.symm ▸ hx.1) (h₂.symm ▸ hy.1)
    rw [hl] at h₁
    exact h₁.symm.trans h₂
  · intro y hy
    obtain ⟨i,hi⟩ := (trF hy.2).exists
    have hx : y + i ∈ F ∩ C E F := ⟨hi,good_add hy.2 i⟩
    have he : y + i + ((-i : ℤ) : ℝ) = y := by simp
    have hki := (trE hx.2).unique (hk _ hx) (y₂ := -i) (he.symm ▸ hy.1)
    exact ⟨_, hx, by dsimp only; rw [hki, he]⟩

/-- The transformation a followed by the unique translation into the original tile.
The transformation T is extended by the identity off the cleaned tile. -/
structure Data (E F : Set ℝ) where
  m : Motion
  e : IsWaveletSet E
  f : IsWaveletSet F
  ha : BijOn (fun x => 2 ^ m.j x * x) (E ∩ C E F) (F ∩ C E F)
  ht : BijOn m.T (E ∩ C E F) (E ∩ C E F)
  shift : ∀ x, ∃ k : ℤ, m.T x = 2 ^ m.j x * x + k
  off : ∀ x ∉ E ∩ C E F, m.T x = x ∧ m.j x = 0

theorem data_exists (hE : IsWaveletSet E) (hF : IsWaveletSet F) : Nonempty (Data E F) := by
  classical
  let B := E ∩ C E F
  have hb : MeasurableSet B := hE.measurable.inter (measurable_C hE hF)
  obtain ⟨j,mj,hj,hz⟩ := selector hb (fun i => (fun x => (2:ℝ)^i * x) ⁻¹' F)
    (fun _ => hF.measurable.preimage (measurable_const.mul measurable_id)) (fun _ h => dyF h.2)
  obtain ⟨k,mk,hk,_⟩ := selector (hF.measurable.inter (measurable_C hE hF))
    (fun i => (fun x => x + (i : ℝ)) ⁻¹' E)
    (fun _ => hE.measurable.preimage (measurable_id.add_const _)) (fun _ h => trE h.2)
  let a := fun x => (2:ℝ) ^ j x * x
  let b := fun y => y + (k y : ℝ)
  let T := fun x => if x ∈ B then b (a x) else x
  have ma : Measurable a :=
    ((measurable_of_countable (fun i : ℤ => (2:ℝ) ^ i)).comp mj).mul measurable_id
  have mb : Measurable b :=
    measurable_id.add ((measurable_of_countable ((↑) : ℤ → ℝ)).comp mk)
  have mt : Measurable T := Measurable.ite hb (mb.comp ma) measurable_id
  have ha : BijOn a B (F ∩ C E F) := dy_bij (j := j) hj
  have hba : BijOn (b ∘ a) B B := (tr_bij (k := k) hk).comp ha
  have ht : BijOn T B B := hba.congr fun x hx => by simp [T, hx]
  have hi : Function.Injective T := by
    intro x y he
    by_cases hx : x ∈ B
    · by_cases hy : y ∈ B
      · exact ht.injOn hx hy he
      · have : T x ∈ B := ht.mapsTo hx
        rw [he, show T y = y by simp [T,hy]] at this
        exact (hy this).elim
    · by_cases hy : y ∈ B
      · have : T y ∈ B := ht.mapsTo hy
        rw [← he, show T x = x by simp [T,hx]] at this
        exact (hx this).elim
      · simpa [T,hx,hy] using he
  have hs : ∀ x, ∃ i : ℤ, T x = 2 ^ j x * x + i := by
    intro x
    by_cases hx : x ∈ B
    · exact ⟨k (a x), by simp [T,hx,b,a]⟩
    · exact ⟨0, by simp [T,hx,hz x hx]⟩
  have hq : ∀ x, ∃ q : ℚ, T x = 2 ^ j x * x + q := by
    intro x
    obtain ⟨i,hi⟩ := hs x
    exact ⟨i, by simpa using hi⟩
  exact ⟨⟨⟨T, j, hi, mt, mj, hq⟩, hE, hF, ha, ht, hs,
    fun x hx => ⟨ite_eq_right hx,hz x hx⟩⟩⟩

namespace Data

variable (d : Data E F)

abbrev a (x : ℝ) := 2 ^ d.m.j x * x

theorem measurable_a : Measurable d.a :=
  ((measurable_of_countable (fun i : ℤ => (2:ℝ) ^ i)).comp d.m.mj).mul measurable_id

theorem D_subset : d.m.D ⊆ E ∩ C E F := by
  intro x hx
  by_contra hn
  have h := hx 0
  simp [Motion.J, (d.off x hn).2] at h

theorem sat_subset : d.m.sat d.m.W ⊆ E ∩ C E F := by
  intro x hx
  obtain ⟨i,j,w,hw,he⟩ := d.m.mem_sat.mp hx
  have h : d.m.T^[j] w ∈ E ∩ C E F := (d.ht.mapsTo.iterate _) (d.D_subset hw.1)
  by_contra hn
  rw [he, Function.iterate_fixed (d.off x hn).1] at h
  exact hn h

theorem U_subset (t : I) : d.m.U t ⊆ E ∩ C E F :=
  (d.m.U_subset t).trans d.sat_subset

theorem null_bad : volume d.m.bad = 0 :=
  d.m.null_bad ((measure_mono (d.D_subset.trans inter_subset_left)).trans_lt
    (by rw [d.e.volume_eq_one]; exact ENNReal.one_lt_top)).ne

end Data
end Wavelets.Exchange.Reduction
