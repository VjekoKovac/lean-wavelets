module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Data.Set.Card

/-!
# Pivots of a finite-dimensional wavelet fiber

The triangular construction in Section 3 of *Wavelets Connectivity Problem*,
attributed there to Gustavo Garrigós. The ambient space is the full complex
sequence space on the integers. An enumeration chooses the order of its
coordinates. Positions start at zero, so that `σ 0` is the first coordinate.
-/

@[expose] public section

noncomputable section
namespace Wavelets.Fiber

open scoped lp
open Submodule Module

abbrev H := ℓ²(ℤ, ℂ)

variable (σ : ℕ ≃ ℤ) (J : Submodule ℂ H)

/-- A normalized column with first nonzero coordinate in position `p`. -/
def Triangular (p : ℕ) (x : H) : Prop :=
  x (σ p) = 1 ∧ ∀ q < p, x (σ q) = 0

/-- The paper's minimal coordinate set, in positions rather than integer labels. -/
def pivots : Set ℕ :=
  {p | ∃ x ∈ J, x (σ p) ≠ 0 ∧ ∀ q < p, x (σ q) = 0}

theorem pivots_mono {J K : Submodule ℂ H} (h : J ≤ K) :
    pivots σ J ⊆ pivots σ K := by
  rintro p ⟨x, hx, hp⟩
  exact ⟨x, h hx, hp⟩

theorem exists_column (p : pivots σ J) : ∃ x ∈ J, Triangular σ p x := by
  obtain ⟨x, hx, h, hzero⟩ := p.property
  refine ⟨(x (σ p))⁻¹ • x, J.smul_mem _ hx, ?_, ?_⟩
  · exact inv_mul_cancel₀ h
  · intro q hq
    change (x (σ p))⁻¹ * x (σ q) = 0
    rw [hzero q hq, mul_zero]

/-- Every finite relation vanishes, by inspecting its earliest active column. -/
theorem triangular_independent {s : Set ℕ} (v : s → H)
    (hv : ∀ i : s, Triangular σ i (v i)) : LinearIndependent ℂ v := by
  classical
  rw [linearIndependent_iff']
  intro t c h i hi
  by_contra hne
  let u := t.filter (fun j => c j ≠ 0)
  have hu : u.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨hi, hne⟩⟩
  let p := u.min' hu
  obtain ⟨hpt, hp⟩ := Finset.mem_filter.mp (show p ∈ u from u.min'_mem hu)
  have hsum : ∑ j ∈ t, c j * v j (σ p) = 0 := by
    let f : H →ₗ[ℂ] ℂ := lp.evalₗ (fun _ : ℤ => ℂ) 2 (σ p)
    have he := congrArg f h
    rw [map_sum, map_zero] at he
    exact he
  rw [Finset.sum_eq_single_of_mem p hpt, (hv p).1, mul_one] at hsum
  · exact hp hsum
  · intro j hj hjp
    by_cases hz : c j = 0
    · rw [hz, zero_mul]
    have hle : p ≤ j := Finset.min'_le u j (Finset.mem_filter.mpr ⟨hj, hz⟩)
    rw [(hv j).2 p (show p < j from lt_of_le_of_ne hle (Ne.symm hjp)), mul_zero]

/-- A choice of lower triangular columns, with no row reduction required. -/
def column (p : pivots σ J) : H := (exists_column σ J p).choose

theorem column_mem (p : pivots σ J) : column σ J p ∈ J :=
  (exists_column σ J p).choose_spec.1

theorem column_triangular (p : pivots σ J) : Triangular σ p (column σ J p) :=
  (exists_column σ J p).choose_spec.2

private theorem independent_in_subspace :
    LinearIndependent ℂ (fun p : pivots σ J => (⟨column σ J p, column_mem σ J p⟩ : J)) :=
  LinearIndependent.of_comp J.subtype
    (triangular_independent σ (column σ J) (column_triangular σ J))

/-- The pivot coordinates separate all vectors of the subspace. -/
theorem separated {x : H} (hx : x ∈ J)
    (h : ∀ p : pivots σ J, x (σ p) = 0) : x = 0 := by
  classical
  by_contra hne
  have hex : ∃ p, x (σ p) ≠ 0 := by
    by_contra! hzero
    apply hne
    refine lp.ext (funext fun k => ?_)
    obtain ⟨p, rfl⟩ := σ.surjective k
    exact hzero p
  let p := Nat.find hex
  have hp : p ∈ pivots σ J :=
    ⟨x, hx, Nat.find_spec hex, fun q hq => not_not.mp (Nat.find_min hex hq)⟩
  exact Nat.find_spec hex (h ⟨p, hp⟩)

variable [FiniteDimensional ℂ J]

theorem finite_pivots : (pivots σ J).Finite :=
  Set.finite_coe_iff.mp (independent_in_subspace σ J).finite

/-- The pivot count is the dimension. The reverse bound follows from the
injective restriction map to the pivot coordinates. -/
theorem ncard_pivots : (pivots σ J).ncard = finrank ℂ J := by
  classical
  let := (finite_pivots σ J).fintype
  rw [← Set.fintypeCard_eq_ncard]
  refine le_antisymm (independent_in_subspace σ J).fintype_card_le_finrank ?_
  let f : J →ₗ[ℂ] (pivots σ J → ℂ) :=
    { toFun := fun x p => (x.val : H) (σ p)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hf : Function.Injective f := by
    intro x y he
    apply sub_eq_zero.mp
    apply Subtype.ext
    apply separated σ J (x-y).property
    intro p
    exact sub_eq_zero.mpr (congrFun he p)
  simpa using LinearMap.finrank_le_finrank_of_injective hf

/-- Any choice of normalized triangular columns is a basis in the ambient
space formulation (linear independence and equality of spans). -/
theorem triangular_basis (v : pivots σ J → H)
    (hmem : ∀ p, v p ∈ J) (hv : ∀ p : pivots σ J, Triangular σ p (v p)) :
    LinearIndependent ℂ v ∧ span ℂ (Set.range v) = J := by
  have hlin := triangular_independent σ v hv
  let := (finite_pivots σ J).fintype
  refine ⟨hlin, Submodule.eq_of_le_of_finrank_eq ?_ ?_⟩
  · exact span_le.mpr <| Set.range_subset_iff.mpr hmem
  · rw [finrank_span_eq_card hlin, ← ncard_pivots σ J, ← Set.fintypeCard_eq_ncard]

/-- Adjoining a vector creates precisely one extra pivot. -/
theorem extra_pivot {u : H} (hu : u ∉ J) :
    ∃ p, pivots σ (J ⊔ ℂ ∙ u) \ pivots σ J = {p} := by
  have hdim := J.finrank_sup_add_finrank_inf_eq (ℂ ∙ u)
  have hn : u ≠ 0 := fun h => hu (h.symm ▸ J.zero_mem)
  rw [(disjoint_span_singleton_of_notMem hu).eq_bot, finrank_bot, add_zero,
    finrank_span_singleton hn] at hdim
  apply Set.ncard_eq_one.mp
  rw [Set.ncard_sdiff (pivots_mono σ (show J ≤ J ⊔ ℂ ∙ u from le_sup_left))
    (finite_pivots σ J), ncard_pivots, ncard_pivots,
    hdim, Nat.add_sub_cancel_left]

end Wavelets.Fiber
