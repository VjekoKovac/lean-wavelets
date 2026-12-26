module

public import Wavelets.ReductionData

/-! # Switching a family of entire orbits

At any parameter we remove U from the original tile E and add its image
under the dyadic representative map into the target F. We track both tilings
and the exact position of the cut defining the generalized scaling set.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal symmDiff unitInterval Topology

namespace Wavelets.Exchange.Reduction

variable {E F : Set ℝ}

/-- The entire negative half of the dilation orbit below the unique representative. -/
theorem core_criterion {x : ℝ} {a : ℤ} (h : ∀ i : ℤ, (2:ℝ) ^ i * x ∈ E ↔ i = a)
    (q : ℤ) : 2 ^ q * x ∈ core E ↔ q < a := by
  constructor
  · rintro ⟨j,hj,hx⟩
    rw [← zpow_natCast, ← mul_assoc, ← zpow_add₀ (by norm_num : (2:ℝ) ≠ 0), h] at hx
    omega
  · intro hq
    refine ⟨(a-q).toNat, by omega, ?_⟩
    rw [← zpow_natCast, ← mul_assoc, ← zpow_add₀ (by norm_num : (2:ℝ) ≠ 0), h]
    omega

namespace Data
variable (d : Data E F)

/-- The orbit exchange at time t. -/
def G (t : I) := (E \ d.m.U t) ∪ d.a '' d.m.U t

theorem G_zero : d.G 0 = E := by simp [G, d.m.U_zero]

theorem G_measurable (t : I) : MeasurableSet (d.G t) :=
  (d.e.measurable.diff (d.m.measurable_U t)).union
    ((d.m.measurable_U t).image_of_measurable_injOn d.measurable_a
      (d.ha.injOn.mono (d.U_subset t)))

theorem G_continuous : ∀ t, Tendsto (fun s => volume (d.G s ∆ d.G t)) (𝓝 t) (𝓝 0) := by
  apply continuous_in_measure d.G_measurable (d.e.measurable.union d.f.measurable)
  · exact (measure_union_lt_top (by rw [d.e.volume_eq_one]; exact ENNReal.one_lt_top)
      (by rw [d.f.volume_eq_one]; exact ENNReal.one_lt_top)).ne
  · intro t
    exact union_subset_union sdiff_subset ((image_mono (d.U_subset t)).trans
      (d.ha.mapsTo.image_subset.trans inter_subset_left))
  · intro t
    have hu : ∀ᵐ x ∂volume, ∀ᶠ s in 𝓝 t, x ∈ d.m.U s ↔ x ∈ d.m.U t := by
      simpa using d.m.ae_sat_image Function.injective_id.injOn t
    filter_upwards [hu, d.m.ae_sat_image (d.ha.injOn.mono d.sat_subset) t] with x hx hx'
    filter_upwards [hx,hx'] with s hs hs'
    simp only [G, mem_union, Set.mem_sdiff, hs, hs', a]

theorem translation (t : I) {x : ℝ} (hx : x ∈ C E F) :
    ∃! k : ℤ, x + (k : ℝ) ∈ d.G t := by
  obtain ⟨k,hk,hu⟩ := trE hx
  by_cases h : x + k ∈ d.m.U t
  · obtain ⟨y,hy,he⟩ := d.ht.surjOn (d.U_subset t h)
    have hyt : y ∈ d.m.U t := (d.m.U_invariant t y).mp (he.symm ▸ h)
    obtain ⟨j,hj⟩ := d.shift y
    have ha : d.a y = x + ((k-j : ℤ) : ℝ) := by
      rw [Int.cast_sub, ← add_sub_assoc, ← he, hj, add_sub_cancel_right]
    refine ⟨k-j, Or.inr ⟨y,hyt,ha⟩, ?_⟩
    rintro n (hn | ⟨z,hz,hz'⟩)
    · exact (hn.2 (by rw [hu n hn.1]; exact h)).elim
    · exact (trF hx).unique (hz' ▸ (d.ha.mapsTo (d.U_subset t hz)).1)
        (ha ▸ (d.ha.mapsTo hy).1)
  · refine ⟨k, Or.inl ⟨hk,h⟩, ?_⟩
    rintro n (hn | ⟨z,hz,hz'⟩)
    · exact hu n hn.1
    · obtain ⟨j,hj⟩ := d.shift z
      have he : d.m.T z = x + ((n+j : ℤ) : ℝ) := by
        change 2 ^ d.m.j z * z = x + n at hz'
        rw [hj,hz',Int.cast_add,add_assoc]
      have hzt := (d.m.U_invariant t z).mpr hz
      rw [he] at hzt
      exact (h (by rwa [hu (n+j) (d.U_subset t hzt).1] at hzt)).elim

open Classical in
def degree (t : I) (x : ℝ) : ℤ := if x ∈ d.m.U t then d.m.j x else 0

theorem hitF {x : ℝ} (hx : x ∈ E ∩ C E F) (i : ℤ) :
    2 ^ i * x ∈ F ↔ i = d.m.j x := by
  have ha := (d.ha.mapsTo hx).1
  exact ⟨fun h => (dyF hx.2).unique h ha, fun he => he.symm ▸ ha⟩

theorem hitG (t : I) {x : ℝ} (hx : x ∈ E ∩ C E F) (i : ℤ) :
    2 ^ i * x ∈ d.G t ↔ i = d.degree t x := by
  constructor
  · rintro (hi | ⟨y, hy, he⟩)
    · have h := (dyE hx.2).unique hi.1 (y₂ := 0) (by simpa using hx.1)
      subst i
      have hn : x ∉ d.m.U t := by simpa using hi.2
      simp [degree,hn]
    · have hif : 2 ^ i * x ∈ F := he ▸ (d.ha.mapsTo (d.U_subset t hy)).1
      have h := (d.hitF hx i).mp hif
      subst i
      have he' : y = x := d.ha.injOn (d.U_subset t hy) hx he
      subst y
      simp [degree,hy]
  · rintro rfl
    by_cases h : x ∈ d.m.U t
    · exact Or.inr ⟨x,h,by simp [degree,h,a]⟩
    · simpa [degree,h] using (show x ∈ d.G t from Or.inl ⟨hx.1,h⟩)

theorem dilation (t : I) {x : ℝ} (hx : x ∈ C E F) :
    ∃! k : ℤ, 2 ^ k * x ∈ d.G t := by
  obtain ⟨k,hk⟩ := (dyE hx).exists
  have hb : 2 ^ k * x ∈ E ∩ C E F := ⟨hk,good_mul hx k⟩
  have hh (i : ℤ) : 2 ^ i * x ∈ d.G t ↔ i-k = d.degree t (2 ^ k * x) := by
    rw [← d.hitG t hb, ← mul_assoc, ← zpow_add₀ (by norm_num : (2:ℝ) ≠ 0), sub_add_cancel]
  exact ⟨d.degree t (2 ^ k * x) + k, (hh _).mpr (add_sub_cancel_right _ _),
    fun i hi => sub_eq_iff_eq_add.mp ((hh i).mp hi)⟩

theorem G_isWaveletSet (t : I) : IsWaveletSet (d.G t) where
  measurable := d.G_measurable t
  translates := (ae_C d.e d.f).mono fun _ hx => (one_iff_unique _).mpr (d.translation t hx)
  dilates := (ae_C d.e d.f).mono fun _ hx => (one_iff_unique _).mpr (d.dilation t hx)

end Data
end Wavelets.Exchange.Reduction
