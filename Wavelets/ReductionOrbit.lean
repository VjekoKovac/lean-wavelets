module

public import Wavelets.ExchangePath
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! # The contracting part of the orbit exchange

In the unrestricted reduction of §5, T is the map from the initial tile back
to itself obtained by a dyadic dilation followed by an integer translation.
Extend it by the identity off its domain. The proof here needs only injectivity
and countably many affine pieces. The first-visit selector omits a null set.
We show this directly by applying the first-return contraction to the omitted
part of D itself.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal symmDiff unitInterval Topology Pointwise

namespace Wavelets.Exchange.Reduction

structure Motion where
  T : ℝ → ℝ
  j : ℝ → ℤ
  inj : Function.Injective T
  mt : Measurable T
  mj : Measurable j
  affine : ∀ x, ∃ q : ℚ, T x = 2 ^ j x * x + q

namespace Motion

variable (m : Motion)

def J : ℕ → ℝ → ℤ
  | 0 => fun _ => 0
  | n+1 => fun x => J n x + m.j (m.T^[n] x)

theorem measurable_J (n : ℕ) : Measurable (m.J n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih => exact ih.add (m.mj.comp (m.mt.iterate n))

theorem iter_affine (n : ℕ) (x : ℝ) :
    ∃ q : ℚ, m.T^[n] x = 2 ^ m.J n x * x + q := by
  induction n with
  | zero => exact ⟨0, by simp [J]⟩
  | succ n ih =>
    obtain ⟨q, hq⟩ := ih
    obtain ⟨r, hr⟩ := m.affine (m.T^[n] x)
    refine ⟨(2:ℚ) ^ m.j (m.T^[n] x) * q + r, ?_⟩
    rw [Function.iterate_succ_apply', hr, J, zpow_add₀ (by norm_num : (2:ℝ) ≠ 0)]
    push_cast
    rw [hq]
    ring

/-- All positive prefixes of the logarithmic slope have negative sum. -/
def D : Set ℝ := {x | ∀ n : ℕ, m.J (n+1) x < 0}

theorem measurable_D : MeasurableSet m.D := by
  rw [D, ofPred_forall]
  exact MeasurableSet.iInter fun n => measurableSet_lt (m.measurable_J _) measurable_const

/-- The first visit, if it exists. -/
def W : Set ℝ := m.D \ ⋃ n : ℕ, m.T^[n+1] '' m.D

theorem measurable_W : MeasurableSet m.W :=
  m.measurable_D.diff (MeasurableSet.iUnion fun _ =>
    m.measurable_D.image_of_measurable_injOn (m.mt.iterate _) (m.inj.iterate _).injOn)

/-- A union of orbits, defined using nonnegative iteration in both directions. -/
def sat (A : Set ℝ) := ⋃ i : ℕ, ⋃ j : ℕ, (m.T^[i]) ⁻¹' (m.T^[j] '' A)

theorem measurable_sat {A : Set ℝ} (hA : MeasurableSet A) : MeasurableSet (m.sat A) :=
  MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun _ =>
    (hA.image_of_measurable_injOn (m.mt.iterate _) (m.inj.iterate _).injOn).preimage
      (m.mt.iterate _)

theorem mem_sat {A : Set ℝ} {x : ℝ} :
    x ∈ m.sat A ↔ ∃ i j : ℕ, ∃ w ∈ A, m.T^[j] w = m.T^[i] x := by
  simp only [sat, mem_iUnion, mem_preimage, mem_image]

theorem subset_sat (A : Set ℝ) : A ⊆ m.sat A := fun x hx =>
  m.mem_sat.mpr ⟨0, 0, x, hx, rfl⟩

theorem sat_mono {A B : Set ℝ} (h : A ⊆ B) : m.sat A ⊆ m.sat B :=
  iUnion_mono fun _ => iUnion_mono fun _ => preimage_mono (image_mono h)

theorem invariant (A : Set ℝ) (x : ℝ) : m.T x ∈ m.sat A ↔ x ∈ m.sat A := by
  rw [m.mem_sat, m.mem_sat]
  constructor
  · rintro ⟨i, j, w, hw, h⟩
    exact ⟨i+1, j, w, hw, h⟩
  · rintro ⟨i, j, w, hw, h⟩
    refine ⟨i, j+1, w, hw, ?_⟩
    rw [Function.iterate_succ_apply', h, ← Function.iterate_succ_apply' m.T i x,
      Function.iterate_succ_apply]

theorem invariant_iter (A : Set ℝ) (n : ℕ) (x : ℝ) : m.T^[n] x ∈ m.sat A ↔ x ∈ m.sat A := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', invariant, ih]

theorem unique_visit {w v : ℝ} (hw : w ∈ m.W) (hv : v ∈ m.W)
    {i j : ℕ} (h : m.T^[i] w = m.T^[j] v) : w = v := by
  rcases lt_trichotomy i j with hij | hij | hij
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hij
    rw [show i + k + 1 = i + (k+1) by omega, Function.iterate_add_apply] at h
    exact (hw.2 (mem_iUnion.mpr ⟨k, v, hv.1, ((m.inj.iterate i) h).symm⟩)).elim
  · subst j
    exact (m.inj.iterate i) h
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hij
    rw [show j + k + 1 = j + (k+1) by omega, Function.iterate_add_apply] at h
    exact (hv.2 (mem_iUnion.mpr ⟨k, w, hw.1, (m.inj.iterate j) h⟩)).elim

theorem common_visit {w v x : ℝ} (hw : w ∈ m.W) (hv : v ∈ m.W)
    {i j a b : ℕ} (h : m.T^[j] w = m.T^[i] x) (h' : m.T^[b] v = m.T^[a] x) : w = v := by
  apply m.unique_visit hw hv (i := a+j) (j := i+b)
  rw [Function.iterate_add_apply, Function.iterate_add_apply, h, h',
    ← Function.iterate_add_apply, add_comm, Function.iterate_add_apply]

/-- Points of D in orbits missed by the selector. -/
def bad := m.D \ m.sat m.W

theorem measurable_bad : MeasurableSet m.bad :=
  m.measurable_D.diff (m.measurable_sat m.measurable_W)

/-- First positive return pieces on the exceptional part. -/
def piece (n : ℕ) : Set ℝ :=
  (m.bad ∩ (m.T^[n+1]) ⁻¹' m.bad) \ ⋃ k < n, (m.T^[k+1]) ⁻¹' m.bad

theorem measurable_piece (n : ℕ) : MeasurableSet (m.piece n) :=
  (m.measurable_bad.inter (m.measurable_bad.preimage (m.mt.iterate _))).diff
    (MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun _ =>
      m.measurable_bad.preimage (m.mt.iterate _))

theorem piece_disjoint : Pairwise (Function.onFun Disjoint m.piece) := by
  intro i j hij
  apply disjoint_left.mpr
  intro x hi hj
  rcases lt_or_gt_of_ne hij with h | h
  · exact hj.2 (mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨h, hi.1.2⟩⟩)
  · exact hi.2 (mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨h, hj.1.2⟩⟩)

theorem has_previous {x : ℝ} (hx : x ∈ m.bad) : ∃ n : ℕ, x ∈ m.T^[n+1] '' m.bad := by
  have hn : x ∉ m.W := fun h => hx.2 (m.subset_sat _ h)
  have he : x ∈ ⋃ n : ℕ, m.T^[n+1] '' m.D := by
    by_contra h
    exact hn ⟨hx.1, h⟩
  obtain ⟨n, y, hy, rfl⟩ := mem_iUnion.mp he
  exact ⟨n, y, ⟨hy, fun h => hx.2 ((m.invariant_iter _ _ _).mpr h)⟩, rfl⟩

theorem bad_cover : m.bad ⊆ ⋃ n, m.T^[n+1] '' m.piece n := by
  classical
  intro x hx
  have h := m.has_previous hx
  let n := Nat.find h
  have hmin : ∀ k < n, x ∉ m.T^[k+1] '' m.bad := fun k hk => Nat.find_min h hk
  obtain ⟨y, hy, hxy⟩ : x ∈ m.T^[n+1] '' m.bad := Nat.find_spec h
  refine mem_iUnion.mpr ⟨n, y, ⟨⟨hy, show m.T^[n+1] y ∈ m.bad from hxy.symm ▸ hx⟩, ?_⟩, hxy⟩
  intro hprev
  obtain ⟨k, hk⟩ := mem_iUnion.mp hprev
  obtain ⟨hkn, hky⟩ := mem_iUnion.mp hk
  refine hmin (n-k-1) (by omega) ⟨m.T^[k+1] y, hky, ?_⟩
  rw [← Function.iterate_add_apply, show n-k-1+1+(k+1) = n+1 by omega, hxy]

/-- Countable partition by exponent and rational intercept. -/
def cell (n : ℕ) (u : ℤ × ℚ) : Set ℝ :=
  (m.piece n ∩ {x | m.J (n+1) x = u.1}) ∩
    {x | m.T^[n+1] x = 2 ^ u.1 * x + u.2}

theorem measurable_cell (n : ℕ) (u : ℤ × ℚ) : MeasurableSet (m.cell n u) :=
  ((m.measurable_piece n).inter (measurableSet_eq_fun (m.measurable_J _) measurable_const)).inter
    (measurableSet_eq_fun (m.mt.iterate _) ((measurable_const.mul measurable_id).add_const _))

theorem cell_disjoint (n : ℕ) : Pairwise (Function.onFun Disjoint (m.cell n)) := by
  intro u v huv
  apply disjoint_left.mpr
  intro x hx hy
  have he : u.1 = v.1 := hx.1.2.symm.trans hy.1.2
  apply huv
  refine Prod.ext he ?_
  have eq : 2 ^ u.1 * x + u.2 = 2 ^ v.1 * x + v.2 := hx.2.symm.trans hy.2
  rw [he] at eq
  exact Rat.cast_injective (add_left_cancel eq)

theorem cells (n : ℕ) : ⋃ u, m.cell n u = m.piece n := by
  apply Subset.antisymm (iUnion_subset fun _ => fun _ h => h.1.1)
  intro x hx
  obtain ⟨q,hq⟩ := m.iter_affine (n+1) x
  exact mem_iUnion.mpr ⟨(m.J (n+1) x,q), ⟨hx,rfl⟩, hq⟩

theorem cell_bound (n : ℕ) (u : ℤ × ℚ) :
    volume (m.T^[n+1] '' m.cell n u) ≤ ENNReal.ofReal (1/2) * volume (m.cell n u) := by
  rcases (m.cell n u).eq_empty_or_nonempty with h | ⟨x,hx⟩
  · simp [h]
  have hn : m.J (n+1) x < 0 := hx.1.1.1.1.1 n
  have he : m.J (n+1) x = u.1 := hx.1.2
  have hl : (2 : ℝ) ^ u.1 ≤ 1/2 := by
    simpa [one_div] using zpow_le_zpow_right₀ (by norm_num : (1:ℝ) ≤ 2)
      (by omega : u.1 ≤ (-1 : ℤ))
  have hs : m.T^[n+1] '' m.cell n u ⊆ (u.2 : ℝ) +ᵥ ((2 : ℝ) ^ u.1 • m.cell n u) := by
    rintro _ ⟨y,hy,rfl⟩
    refine ⟨(2 : ℝ) ^ u.1 * y, ⟨y,hy,rfl⟩, ?_⟩
    exact (add_comm _ _).trans (Eq.symm hy.2)
  apply (measure_mono hs).trans
  rw [measure_vadd, Measure.addHaar_smul_of_nonneg volume (zpow_nonneg zero_le_two _),
    Module.finrank_self, pow_one]
  exact mul_le_mul_left (ENNReal.ofReal_mono hl) _

theorem piece_bound (n : ℕ) :
    volume (m.T^[n+1] '' m.piece n) ≤ ENNReal.ofReal (1/2) * volume (m.piece n) := by
  rw [← m.cells n, image_iUnion, measure_iUnion (m.cell_disjoint n) (m.measurable_cell n)]
  exact (measure_iUnion_le _).trans ((ENNReal.tsum_le_tsum (m.cell_bound n)).trans_eq
    ENNReal.tsum_mul_left)

/-- The missed set is null. The branch estimates use that every return exponent
is a strictly negative integer. -/
theorem null_bad (hfin : volume m.D ≠ ∞) : volume m.bad = 0 := by
  have hf : volume m.bad ≠ ∞ := ((measure_mono (show m.bad ⊆ m.D from sdiff_subset)).trans_lt
    (lt_top_iff_ne_top.mpr hfin)).ne
  have hsub : ⋃ n, m.piece n ⊆ m.bad := iUnion_subset fun _ => fun _ h => h.1.1
  have h : volume m.bad ≤ ENNReal.ofReal (1/2) * volume m.bad := calc
    _ ≤ _ := measure_mono m.bad_cover
    _ ≤ _ := measure_iUnion_le _
    _ ≤ _ := ENNReal.tsum_le_tsum m.piece_bound
    _ = ENNReal.ofReal (1/2) * volume (⋃ n, m.piece n) := by
      rw [ENNReal.tsum_mul_left, measure_iUnion m.piece_disjoint m.measurable_piece]
    _ ≤ _ := by gcongr
  by_contra hn
  have hlt : ENNReal.ofReal (1/2) < 1 := ENNReal.ofReal_lt_one.mpr (by norm_num)
  exact (ENNReal.mul_lt_mul_left hn hf hlt).not_ge ((one_mul _).trans_le h)

theorem countable_sat {A : Set ℝ} (h : A.Countable) : (m.sat A).Countable :=
  countable_iUnion fun i => countable_iUnion fun j =>
    (h.image (m.T^[j])).preimage (m.inj.iterate i)

def U (t : I) := m.sat (cut m.W t)

theorem measurable_U (t : I) : MeasurableSet (m.U t) :=
  m.measurable_sat (measurable_cut m.measurable_W t)

theorem U_zero : m.U 0 = ∅ := by simp [U, cut_zero, sat]

theorem U_one : m.U 1 = m.sat m.W := by rw [U, cut_one]

theorem U_subset (t : I) : m.U t ⊆ m.sat m.W := m.sat_mono (cut_subset _ _)

theorem U_invariant (t : I) (x : ℝ) : m.T x ∈ m.U t ↔ x ∈ m.U t :=
  m.invariant _ x

theorem crossing {x w : ℝ} (hw : w ∈ m.W) {i j : ℕ} (h : m.T^[j] w = m.T^[i] x)
    (s : I) : x ∈ m.U s ↔ threshold w ≤ (s : ℝ) := by
  constructor
  · intro hx
    obtain ⟨a,b,v,hv,h'⟩ := m.mem_sat.mp hx
    rw [m.common_visit hw hv.1 h h']
    exact hv.2
  · exact fun hs => m.mem_sat.mpr ⟨i,j,w,⟨hw,hs⟩,h⟩

/-- On every selected orbit the switch occurs at a single time. For a fixed time
the exceptional set is contained in the image of one countable orbit. -/
theorem ae_sat_image {f : ℝ → ℝ} (hf : InjOn f (m.sat m.W)) (t : I) :
    ∀ᵐ y ∂volume, ∀ᶠ s in 𝓝 t, y ∈ f '' m.U s ↔ y ∈ f '' m.U t := by
  let Z := {w | threshold w = (t : ℝ)}
  have hz : Z.Subsingleton := fun _ hx _ hy => threshold_inj (Eq.trans hx (Eq.symm hy))
  have hnull : ∀ᵐ y ∂volume, y ∉ f '' (m.sat Z) := by
    simpa only [ae_iff, not_not, ofPred_mem_eq] using
      ((m.countable_sat hz.countable).image f).measure_zero volume
  filter_upwards [hnull] with y hy
  by_cases h : y ∈ f '' m.sat m.W
  · obtain ⟨x,hx,rfl⟩ := h
    obtain ⟨i,j,w,hw,h'⟩ := m.mem_sat.mp hx
    have hmem (s : I) : f x ∈ f '' m.U s ↔ threshold w ≤ (s : ℝ) := by
      rw [← m.crossing hw h' s]
      constructor
      · rintro ⟨z,hz',he⟩
        exact hf (m.U_subset s hz') hx he ▸ hz'
      · exact fun h => mem_image_of_mem f h
    have hne : threshold w ≠ (t : ℝ) :=
      fun he => hy ⟨x, m.mem_sat.mpr ⟨i,j,w,he,h'⟩, rfl⟩
    have hc : Tendsto (fun s : I => (s : ℝ)) (𝓝 t) (𝓝 (t : ℝ)) :=
      continuous_subtype_val.continuousAt
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · filter_upwards [hc.eventually (eventually_gt_nhds hlt)] with s h
      rw [hmem, hmem]
      exact iff_of_true h.le hlt.le
    · filter_upwards [hc.eventually (eventually_lt_nhds hgt)] with s h
      rw [hmem, hmem]
      exact iff_of_false h.not_ge hgt.not_ge
  · have hn (s : I) : y ∉ f '' m.U s := fun hs => h (image_mono (m.U_subset s) hs)
    exact Eventually.of_forall fun s => iff_of_false (hn s) (hn t)

end Motion
end Wavelets.Exchange.Reduction
