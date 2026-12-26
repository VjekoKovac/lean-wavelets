module

public import Wavelets.ExchangeDefs
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
## Simultaneous translation and dilation exchange

This is the elementary exchange in §5 of *Wavelets Connectivity Problem*,
cf. Rzeszotnik and Speegle (2002), Proposition 3.1 for a constant shift.
The matching may vary from point to point. We work directly with the
double sum for the dimension function. Moving a piece up by one octave
adds its integer periodization to the dimension. The two exchanged
pieces have the same periodization at every nonnegative octave, so these
changes balance even when the dimension takes the value infinity.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace Wavelets.Exchange

variable {E T A : Set ℝ} {L : ℕ}

theorem mem_scale (x : ℝ) :
    (2 : ℝ) ^ L * x ∈ scale L E ↔ x ∈ E := by
  constructor
  · rintro ⟨y, hy, he⟩
    exact (mul_left_cancel₀ (pow_ne_zero L (two_ne_zero : (2 : ℝ) ≠ 0)) he) ▸ hy
  · exact fun h => ⟨x, h, rfl⟩

theorem measurable_scale (L : ℕ) (hE : MeasurableSet E) : MeasurableSet (scale L E) := by
  have hc : (2 : ℝ) ^ L ≠ 0 := pow_ne_zero L two_ne_zero
  have hs : scale L E = (fun x => x / (2 : ℝ) ^ L) ⁻¹' E := by
    ext x
    simpa only [mul_div_cancel₀ _ hc, mem_preimage] using
      (mem_scale (L := L) (E := E) (x / (2 : ℝ) ^ L))
  rw [hs]
  exact hE.preimage (measurable_id.div_const _)

theorem Matched.scale_both (hm : Matched T A) (L : ℕ) : Matched (scale L T) (scale L A) := by
  obtain ⟨τ, hτ, hs⟩ := hm
  let c : ℝ := 2 ^ L
  have hc : c ≠ 0 := pow_ne_zero L two_ne_zero
  let f := fun x => c * τ (x / c)
  have he (x : ℝ) : f (c * x) = c * τ x := by simp [f, mul_div_cancel_left₀ _ hc]
  refine ⟨f, ⟨?_, ?_, ?_⟩, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    change f (c * x) ∈ _
    rw [he]
    exact ⟨τ x, hτ.mapsTo hx, rfl⟩
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hxy
    change f (c * x) = f (c * y) at hxy
    rw [he, he] at hxy
    rw [hτ.injOn hx hy (mul_left_cancel₀ hc hxy)]
  · rintro _ ⟨y, hy, rfl⟩
    obtain ⟨x, hx, rfl⟩ := hτ.surjOn hy
    exact ⟨c * x, ⟨x, hx, rfl⟩, he x⟩
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨k, hk⟩ := hs x hx
    refine ⟨(2 : ℤ) ^ L * k, ?_⟩
    change f (c * x) = c * x + _
    rw [he, hk, mul_add]
    simp [c]

/-- Count a matched pair on each integer lattice coset. -/
theorem Matched.per_eq (hm : Matched T A) (x : ℝ) : per (ind A) x = per (ind T) x := by
  classical
  obtain ⟨τ, hτ, hs⟩ := hm
  let g : ℤ → ℝ≥0∞ := fun i => ind T (x + (i : ℝ))
  have hg (i : Function.support g) : x + (i.val : ℝ) ∈ T := by
    by_contra hn
    exact i.property (indicator_of_notMem hn _)
  have hidx (i : Function.support g) : ∃ k : ℤ, τ (x + (i.val : ℝ)) = x + (k : ℝ) := by
    obtain ⟨k, hk⟩ := hs _ (hg i)
    exact ⟨i.val + k, by rw [hk, Int.cast_add, add_assoc]⟩
  choose idx h using hidx
  unfold per
  refine tsum_eq_tsum_of_ne_zero_bij idx ?_ ?_ ?_
  · intro i j hij
    apply Subtype.ext
    have hh := hτ.injOn (hg i) (hg j) (by rw [h, h, hij])
    exact Int.cast_injective (add_left_cancel hh : (i.val : ℝ) = j.val)
  · intro j hj
    have hjA : x + (j : ℝ) ∈ A := by
      by_contra hn
      exact hj (indicator_of_notMem hn _)
    obtain ⟨y, hy, hxy⟩ := hτ.surjOn hjA
    obtain ⟨k, hk⟩ := hs y hy
    have hy' : x + ((j-k : ℤ) : ℝ) = y := by
      rw [Int.cast_sub, ← add_sub_assoc, ← hxy, hk, add_sub_cancel_right]
    have hi : j - k ∈ Function.support g := by
      change ind T (x + ((j-k : ℤ) : ℝ)) ≠ 0
      rw [hy']
      simp [ind, hy]
    let i : Function.support g := ⟨j-k, hi⟩
    have h' : x + (idx i : ℝ) = x + (j : ℝ) := by
      rw [← h]
      exact (congrArg τ hy').trans hxy
    exact ⟨i, Int.cast_injective (add_left_cancel h')⟩
  · intro i
    rw [← h]
    simp [ind, hτ.mapsTo (hg i), hg i]

theorem ind_scale (L : ℕ) (E : Set ℝ) (x : ℝ) :
    ind (scale L E) ((2 : ℝ) ^ L * x) = ind E x := by
  classical
  simp only [ind, indicator, mem_scale]

theorem dyadic_scale (L : ℕ) (E : Set ℝ) (x : ℝ) :
    dyadic (ind (scale L E)) x = dyadic (ind E) x := by
  unfold dyadic
  rw [← (Equiv.addLeft (L : ℤ)).tsum_eq]
  refine tsum_congr fun j => ?_
  change ind (scale L E) ((2 : ℝ) ^ ((L : ℤ) + j) * x) = _
  rw [zpow_add₀ (two_ne_zero : (2 : ℝ) ≠ 0), zpow_natCast,
    mul_assoc, ind_scale]

theorem scale_zero (E : Set ℝ) : scale 0 E = E := by simp [scale]

theorem scale_succ (L : ℕ) (E : Set ℝ) : scale (L + 1) E = scale 1 (scale L E) := by
  simp only [scale, image_image, pow_succ', pow_zero, one_mul, mul_assoc]

theorem dimension_double (E : Set ℝ) (x : ℝ) :
    dimension (scale 1 E) x = per (ind E) x + dimension E x := by
  have hh (j : ℕ) (t : ℝ) :
      ind (scale 1 E) ((2 : ℝ) ^ (j+1) * t) = ind E ((2 : ℝ) ^ j * t) := by
    simpa only [pow_succ', pow_zero, one_mul, mul_assoc] using ind_scale 1 E ((2 : ℝ) ^ j * t)
  unfold dimension dimSum per
  simp_rw [hh]
  rw [tsum_eq_zero_add' ENNReal.summable]
  simp only [pow_zero, one_mul]

theorem Matched.dimension_balance (hm : Matched T A) (L : ℕ) (x : ℝ) :
    dimension A x + dimension (scale L T) x =
      dimension T x + dimension (scale L A) x := by
  induction L with
  | zero => simp [scale_zero, add_comm]
  | succ L ih =>
    rw [scale_succ L T, scale_succ L A, dimension_double, dimension_double,
      (hm.scale_both L).per_eq, add_left_comm, ih, add_left_comm]

theorem per_add (f g : ℝ → ℝ≥0∞) (x : ℝ) : per (f + g) x = per f x + per g x := by
  simp only [per, Pi.add_apply, ENNReal.tsum_add]

theorem dyadic_add (f g : ℝ → ℝ≥0∞) (x : ℝ) :
    dyadic (f + g) x = dyadic f x + dyadic g x := by
  simp only [dyadic, Pi.add_apply, ENNReal.tsum_add]

theorem dimSum_add (f g : ℝ → ℝ≥0∞) (x : ℝ) :
    dimSum (f + g) x = dimSum f x + dimSum g x := by
  simp only [dimSum, Pi.add_apply, ENNReal.tsum_add]

variable {f g : ℝ → ℝ≥0∞}

theorem per_congr (h : f =ᵐ[volume] g) : per f =ᵐ[volume] per g := by
  have ht : ∀ᵐ x ∂volume, ∀ k : ℤ, f (x + (k : ℝ)) = g (x + (k : ℝ)) :=
    ae_all_iff.mpr fun k =>
      (measurePreserving_add_right volume (k : ℝ)).quasiMeasurePreserving.ae_eq_comp h
  exact ht.mono fun _ hx => tsum_congr hx

theorem dyadic_congr (h : f =ᵐ[volume] g) : dyadic f =ᵐ[volume] dyadic g := by
  have ht : ∀ᵐ x ∂volume, ∀ j : ℤ, f ((2 : ℝ) ^ j * x) = g ((2 : ℝ) ^ j * x) :=
    ae_all_iff.mpr fun j =>
      (Measure.quasiMeasurePreserving_smul volume
        (zpow_ne_zero j (two_ne_zero : (2 : ℝ) ≠ 0))).ae_eq_comp h
  exact ht.mono fun _ hx => tsum_congr hx

theorem dimSum_congr (h : f =ᵐ[volume] g) : dimSum f =ᵐ[volume] dimSum g := by
  have ht : ∀ᵐ x ∂volume, ∀ j : ℕ,
      per (fun t => f ((2 : ℝ) ^ (j+1) * t)) x =
      per (fun t => g ((2 : ℝ) ^ (j+1) * t)) x :=
    ae_all_iff.mpr fun j =>
      per_congr ((Measure.quasiMeasurePreserving_smul volume
        (pow_ne_zero (j+1) (two_ne_zero : (2 : ℝ) ≠ 0))).ae_eq_comp h)
  exact ht.mono fun _ hx => tsum_congr hx

private theorem ind_split (ht : T ⊆ E) (ha : A ⊆ E) (hd : Disjoint T A) :
    ind E = ind (E \ (T ∪ A)) + (ind T + ind A) := by
  have he : (E \ (T ∪ A)) ∪ (T ∪ A) = E := sdiff_union_of_subset (union_subset ht ha)
  conv_lhs => rw [← he]
  unfold ind
  rw [indicator_union_of_disjoint disjoint_sdiff_left,
    indicator_union_of_disjoint hd]
  rfl

/-- Count the three pieces with multiplicity first. Unit periodization forces
multiplicity one on their union, so there is no overlap of positive measure. -/
private theorem ind_union_ae (U V W : Set ℝ)
    (h : ∀ᵐ x ∂volume, per (ind U + (ind V + ind W)) x = 1) :
    ind (U ∪ (V ∪ W)) =ᵐ[volume] ind U + (ind V + ind W) := by
  filter_upwards [h] with x hx
  let f := ind U + (ind V + ind W)
  have hle : f x ≤ 1 := by
    have hh := ENNReal.le_tsum (f := fun k : ℤ => f (x + (k : ℝ))) 0
    simpa only [Int.cast_zero, add_zero] using hh.trans_eq hx
  by_cases hu : x ∈ U ∪ (V ∪ W)
  · rw [ind, indicator_of_mem hu]
    refine le_antisymm ?_ hle
    simp only [Pi.add_apply]
    rcases hu with hu|hv|hw
    · rw [ind, indicator_of_mem hu]
      exact le_self_add
    · rw [show ind V x = 1 from indicator_of_mem hv _]
      exact le_self_add.trans le_add_self
    · rw [show ind W x = 1 from indicator_of_mem hw _]
      exact le_add_self.trans le_add_self
  · simp only [mem_union, not_or] at hu
    simp [ind, hu.1, hu.2.1, hu.2.2]

/-- §5, Step 1. Exchange any two matched measurable pieces in a fixed layer.
Only the removed pieces must be disjoint subsets of the original set.
Both tilings and the whole a.e. dimension function are preserved. -/
theorem exchange_preserves (hE : IsWaveletSet E) (hT : MeasurableSet T) (hA : MeasurableSet A)
    (ht : T ⊆ E) (ha : scale L A ⊆ E) (hd : Disjoint T (scale L A)) (hm : Matched T A) :
    IsWaveletSet (exchange E T A L) ∧ dimension (exchange E T A L) =ᵐ[volume] dimension E := by
  let U := E \ (T ∪ scale L A)
  let w := ind U + (ind A + ind (scale L T))
  have hold : ind E = ind U + (ind T + ind (scale L A)) := ind_split ht ha hd
  have hp : ∀ᵐ x ∂volume, per w x = 1 := by
    filter_upwards [hE.translates] with x hx
    rw [← hx, hold]
    simp only [w, per_add, hm.per_eq, (hm.scale_both L).per_eq]
  have hw : ind (exchange E T A L) =ᵐ[volume] w := ind_union_ae U A (scale L T) hp
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · exact (hE.measurable.diff (hT.union (measurable_scale L hA))).union
      (hA.union (measurable_scale L hT))
  · filter_upwards [per_congr hw, hp] with x hx h1 using hx.trans h1
  · filter_upwards [dyadic_congr hw, hE.dilates] with x hx h1
    rw [hx, ← h1, hold]
    simp only [w, dyadic_add, dyadic_scale, add_comm (dyadic (ind A) x) (dyadic (ind T) x)]
  · refine (dimSum_congr hw).trans (Filter.Eventually.of_forall fun x => ?_)
    change dimSum w x = dimSum (ind E) x
    rw [hold]
    simp only [w, dimSum_add]
    exact congrArg (_ + ·) (hm.dimension_balance L x)

end Wavelets.Exchange
