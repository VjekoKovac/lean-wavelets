module

public import Wavelets.ReductionTiles

/-! # First return and the matching of scaling sets

Write a point in dyadic coordinates as 2^q x with x in the original tile E.
Rather than fix arbitrary values of the interpolation map on exceptional
orbits, we record its steps up to the first point in the target scaling set
as an inductive relation. The initial exponent is below the representative
of G. Every later exponent is nonnegative on an unswitched orbit, so a
backward traversal uniquely recovers the initial point.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal symmDiff unitInterval Topology

namespace Wavelets.Exchange.Reduction.Data

variable {E F : Set ℝ} (d : Data E F)

/-- A finite initial segment of the orbit starting in the scaling set of G. -/
inductive Trail (x : ℝ) (q : ℤ) : ℝ → ℤ → Prop where
  | start (hx : x ∈ E ∩ C E F) (hq : q < d.degree 1 x) : Trail x q x q
  | step {y : ℝ} {r : ℤ} (h : Trail x q y r) (hy : y ∉ d.m.U 1) (hr : d.m.j y ≤ r) :
      Trail x q (d.m.T y) (r - d.m.j y)

variable {d} {x y z : ℝ} {q r s : ℤ}

theorem Trail.base (h : d.Trail x q y r) : y ∈ E ∩ C E F := by
  induction h with
  | start hx _ => exact hx
  | step _ _ _ ih => exact d.ht.mapsTo ih

theorem Trail.shift (h : d.Trail x q y r) : ∃ k : ℤ, 2 ^ r * y = 2 ^ q * x + k := by
  induction h with
  | start => exact ⟨0, by simp⟩
  | @step y r _ _ hr ih =>
    obtain ⟨k,hk⟩ := ih
    obtain ⟨l,hl⟩ := d.shift y
    refine ⟨k + 2 ^ (r - d.m.j y).toNat * l, ?_⟩
    rw [hl, mul_add, ← mul_assoc, ← zpow_add₀ (by norm_num : (2:ℝ) ≠ 0),
      sub_add_cancel, hk]
    push_cast
    rw [← zpow_natCast, Int.toNat_of_nonneg (sub_nonneg.mpr hr), add_assoc]

/-- Endpoints determine their starting points, even when the lengths differ. -/
theorem Trail.unique {w : ℝ} {p : ℤ} (h : d.Trail x q y r) (h' : d.Trail w p z s)
    (hy : y = z) (hr : r = s) : x = w ∧ q = p := by
  induction h generalizing z s with
  | start hx hq =>
    cases h' with
    | start => exact ⟨hy,hr⟩
    | @step v a _ hv ha =>
      have hn := mt (d.m.U_invariant 1 v).mp hv
      rw [hy,hr,degree,ite_eq_right hn] at hq
      omega
  | @step v a _ hv ha ih =>
    cases h' with
    | start hw hp =>
      have hn := mt (d.m.U_invariant 1 v).mp hv
      rw [← hy,← hr,degree,ite_eq_right hn] at hp
      omega
    | @step v' a' hh _ _ =>
      have he := d.m.inj hy
      subst v'
      exact ih hh rfl (by omega)

/-- Off the missed null set the path must reach the target cut. -/
theorem reaches (hx : x ∈ E ∩ C E F) (hq : q < d.degree 1 x) (hb : x ∉ d.m.bad) :
    ∃ y r, d.Trail x q y r ∧ r < d.m.j y := by
  have h₀ : d.Trail x q x q := .start hx hq
  by_cases hu : x ∈ d.m.U 1
  · exact ⟨x,q,h₀,by simpa [degree,hu] using hq⟩
  have hneg : q < 0 := by simpa [degree,hu] using hq
  have hD : x ∉ d.m.D := fun h => hb ⟨h,by rwa [← d.m.U_one]⟩
  unfold Motion.D at hD
  simp only [mem_ofPred_eq, not_forall, not_lt] at hD
  obtain ⟨n,hn⟩ := hD
  by_contra! h
  have hs (i : ℕ) : d.Trail x q (d.m.T^[i] x) (q - d.m.J i x) := by
    induction i with
    | zero => simpa [Motion.J] using h₀
    | succ i ih =>
      have hn' : d.m.T^[i] x ∉ d.m.U 1 := mt (d.m.invariant_iter _ i x).mp hu
      rw [Function.iterate_succ_apply', Motion.J, ← sub_sub]
      exact ih.step hn' (h _ _ ih)
  have he := h _ _ (hs n)
  simp only [Motion.J] at hn
  omega

/-- A terminal point records the value of the matching. -/
def Match (d : Data E F) (z z' : ℝ) : Prop :=
  ∃ x q y r, z = 2 ^ q * x ∧ d.Trail x q y r ∧ r < d.m.j y ∧ z' = 2 ^ r * y

theorem Match.in_target (h : d.Match x y) : y ∈ core F := by
  obtain ⟨u,q,v,r,_,ht,hr,rfl⟩ := h
  exact (core_criterion (d.hitF ht.base) r).mpr hr

theorem Match.translation (h : d.Match x y) : ∃ k : ℤ, y = x + k := by
  obtain ⟨u,q,v,r,rfl,ht,_,rfl⟩ := h
  exact ht.shift

theorem Match.unique (h : d.Match x z) (h' : d.Match y z) : x = y := by
  obtain ⟨u,q,v,r,rfl,ht,_,rfl⟩ := h
  obtain ⟨u',q',v',r',rfl,ht',_,he⟩ := h'
  have hu := dyE (good_mul ht.base.2 r)
  have hv : (2:ℝ) ^ (-r) * (2 ^ r * v) = v := by
    rw [zpow_neg,inv_mul_cancel_left₀ (by positivity)]
  have hv' : (2:ℝ) ^ (-r') * (2 ^ r * v) = v' := by
    rw [he,zpow_neg,inv_mul_cancel_left₀ (by positivity)]
  have hr := neg_injective (hu.unique (y₁ := -r) (y₂ := -r')
    (hv.symm ▸ ht.base.1) (hv'.symm ▸ ht'.base.1))
  subst r'
  obtain ⟨rfl,rfl⟩ := ht.unique ht' (hv.symm.trans hv') rfl
  rfl

theorem ae_match (d : Data E F) :
    ∀ᵐ z ∂volume, z ∈ core (d.G 1) → ∃ z', d.Match z z' := by
  have hb : ∀ᵐ x ∂volume, x ∈ d.m.badᶜ := by
    simpa [ae_iff] using d.null_bad
  filter_upwards [ae_C d.e d.f, ae_good hb] with z hz hz'
  intro h
  obtain ⟨k,hk⟩ := (dyE hz).exists
  have hx : 2 ^ k * z ∈ E ∩ C E F := ⟨hk,good_mul hz k⟩
  have he : z = 2 ^ (-k) * (2 ^ k * z) := by
    rw [zpow_neg,inv_mul_cancel_left₀ (by positivity)]
  have hq := (core_criterion (d.hitG 1 hx) (-k)).mp (he ▸ h)
  obtain ⟨y,r,hy,hr⟩ := reaches hx hq (good_subset (good_mul hz' k))
  exact ⟨2 ^ r * y, _,_,_,_,he,hy,hr,rfl⟩

end Wavelets.Exchange.Reduction.Data
