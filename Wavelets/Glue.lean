module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.UnitInterval
public import Mathlib.Topology.Order.ProjIcc
public import Mathlib.Analysis.SpecificLimits.Basic

/-! # Countable concatenation in symmetric difference
On the n-th dyadic interval we traverse the n-th path. At any point short of
the last endpoint only a finite closed cover is needed. The uniform tail
estimate controls the last endpoint without requiring summable path lengths.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped unitInterval ENNReal symmDiff

namespace Wavelets

namespace Glue

def cut (n : ℕ) : ℝ := 1 - (1/2 : ℝ)^n

theorem strict : StrictMono cut := by
  apply strictMono_nat_of_lt_succ
  intro n
  unfold cut
  rw [pow_succ]
  linarith [show 0 < (1/2 : ℝ)^n by positivity]

theorem below (n : ℕ) : cut n < 1 :=
  sub_lt_self _ (by positivity)

theorem tends : Tendsto cut atTop (𝓝 1) := by
  unfold cut
  simpa only [sub_zero] using
    (tendsto_pow_atTop_nhds_zero_of_lt_one (show (0:ℝ) ≤ 1/2 by norm_num)
      (by norm_num)).const_sub 1

def slab (n : ℕ) : Set I := {t | cut n ≤ (t:ℝ) ∧ (t:ℝ) ≤ cut (n+1)}

theorem slab_closed (n : ℕ) : IsClosed (slab n) :=
  (isClosed_le continuous_const continuous_subtype_val).inter
    (isClosed_le continuous_subtype_val continuous_const)

def clock (n : ℕ) (t : I) : I :=
  projIcc 0 1 zero_le_one (((t:ℝ) - cut n) / (cut (n+1) - cut n))

theorem clock_cont (n : ℕ) : Continuous (clock n) :=
  continuous_projIcc.comp (by fun_prop)

theorem clock_left {n : ℕ} {t : I} (ht : (t:ℝ) = cut n) : clock n t = 0 := by
  apply Subtype.ext
  simp [clock, ht, projIcc]

theorem clock_right {n : ℕ} {t : I} (ht : (t:ℝ) = cut (n+1)) : clock n t = 1 := by
  have hp := sub_pos.mpr (strict (Nat.lt_succ_self n))
  apply Subtype.ext
  simp [clock, ht, div_self hp.ne', projIcc]

theorem exists_slab (t : I) (ht : (t:ℝ) < 1) : ∃ n, t ∈ slab n := by
  have he : ∃ n, (t:ℝ) < cut (n+1) :=
    ((tends.comp (tendsto_add_atTop_nat 1)).eventually (lt_mem_nhds ht)).exists
  refine ⟨Nat.find he, ?_, (Nat.find_spec he).le⟩
  generalize hn : Nat.find he = m
  cases m with
  | zero => simpa [cut] using t.property.1
  | succ k =>
    exact le_of_not_gt (Nat.find_min he (show k < Nat.find he by omega))

variable (p : ℕ → I → Set ℝ) (target : Set ℝ)

def join (t : I) : Set ℝ :=
  if ht : (t:ℝ) < 1 then
    p (exists_slab t ht).choose (clock (exists_slab t ht).choose t)
  else target

theorem adjacent (he : ∀ n, p n 1 = p (n+1) 0) {n m : ℕ} {t : I}
    (hn : t ∈ slab n) (hm : t ∈ slab m) (hlt : n < m) :
    p n (clock n t) = p m (clock m t) := by
  have hle : m ≤ n + 1 := strict.le_iff_le.mp (hm.1.trans hn.2)
  have heq : m = n+1 := by omega
  subst m
  have h := le_antisymm hn.2 hm.1
  rw [clock_right h, clock_left h, he]

theorem join_slab (he : ∀ n, p n 1 = p (n+1) 0) {t : I} {n : ℕ}
    (hn : t ∈ slab n) : join p target t = p n (clock n t) := by
  have ht := hn.2.trans_lt (below (n+1))
  rw [join, dite_eq_left ht]
  have hm := (exists_slab t ht).choose_spec
  rcases lt_trichotomy (exists_slab t ht).choose n with h|h|h
  · exact adjacent p he hm hn h
  · rw [h]
  · exact (adjacent p he hn hm h).symm

end Glue

open Glue

theorem glue_sets (p : ℕ → I → Set ℝ) (target : Set ℝ)
    (he : ∀ n, p n 1 = p (n+1) 0)
    (hc : ∀ n s, Tendsto (fun t => volume (p n t ∆ p n s)) (𝓝 s) (𝓝 0))
    (hl : Tendsto (fun n => ⨆ t, volume (p n t ∆ target)) atTop (𝓝 0)) :
    ∃ q : I → Set ℝ, q 0 = p 0 0 ∧ q 1 = target ∧
      (∀ s, Tendsto (fun t => volume (q t ∆ q s)) (𝓝 s) (𝓝 0)) ∧
      ∀ t, q t = target ∨ ∃ n s, q t = p n s := by
  let q := Glue.join p target
  have hpiece {n : ℕ} {t : I} (ht : t ∈ slab n) : q t = p n (clock n t) :=
    join_slab p target he ht
  have hend {s : I} (hs : ¬ (s:ℝ) < 1) : q s = target := dite_eq_right hs
  refine ⟨q, ?_, hend (by simp), ?_, ?_⟩
  · have h₀ : (0:I) ∈ slab 0 := by norm_num [slab, cut]
    rw [hpiece h₀, clock_left (n := 0) (by simp [cut])]
  · intro s
    rw [ENNReal.tendsto_nhds_zero]
    intro ε hε
    have hcont : Tendsto (fun t : I => (t:ℝ)) (𝓝 s) (𝓝 (s:ℝ)) :=
      continuous_subtype_val.continuousAt
    by_cases hs : (s:ℝ) < 1
    · obtain ⟨N,hN⟩ := (tends.eventually (lt_mem_nhds hs)).exists
      have hfin : ∀ᶠ t in 𝓝 s, ∀ n ∈ Finset.range N, t ∈ slab n →
          volume (q t ∆ q s) ≤ ε := by
        apply (eventually_all_finset _).mpr
        intro n _
        by_cases h : s ∈ slab n
        · have hb := (hc n (clock n s)).comp (clock_cont n).continuousAt
          filter_upwards [ENNReal.tendsto_nhds_zero.mp hb ε hε] with t ht ht'
          rw [hpiece ht', hpiece h]
          exact ht
        · filter_upwards [(slab_closed n).isOpen_compl.eventually_mem h] with t ht ht'
          exact (ht ht').elim
      filter_upwards [hfin, hcont.eventually (gt_mem_nhds hN)] with t ht ht'
      obtain ⟨n, hn⟩ := exists_slab t (lt_trans ht' (below N))
      exact ht n (Finset.mem_range.mpr (strict.lt_iff_lt.mp (hn.1.trans_lt ht'))) hn
    · obtain ⟨N,hN⟩ := eventually_atTop.mp (ENNReal.tendsto_nhds_zero.mp hl ε hε)
      have hh := (below N).trans_le (le_of_not_gt hs)
      filter_upwards [hcont.eventually (lt_mem_nhds hh)] with t ht
      rw [hend hs]
      by_cases ht' : (t:ℝ) < 1
      · obtain ⟨n, hn⟩ := exists_slab t ht'
        have hnn : N < n+1 := strict.lt_iff_lt.mp (lt_of_lt_of_le ht hn.2)
        rw [hpiece hn]
        exact (le_iSup (fun u => volume (p n u ∆ target)) (clock n t)).trans (hN n (by omega))
      · simp [hend ht']
  · intro t
    by_cases ht : (t:ℝ) < 1
    · obtain ⟨n, hn⟩ := exists_slab t ht
      exact Or.inr ⟨n, clock n t, hpiece hn⟩
    · exact Or.inl (hend ht)

end Wavelets
