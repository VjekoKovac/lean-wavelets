module

public import Wavelets.Generators

/-! # Reconstruction from a nested family and a one-dimensional detail

We express the orthogonal sum D K = K ⊕ W by testing its orthogonal
complement. The two limit conditions have the precise form needed to rule
out a vector orthogonal to the proposed basis.
-/

@[expose] public section
noncomputable section
namespace Wavelets

open MeasureTheory Submodule Filter Set Topology
open scoped FourierTransform InnerProductSpace ENNReal

theorem D_adj (n : ℤ) (x y : H) : ⟪x,D n y⟫_ℂ = ⟪D (-n) x,y⟫_ℂ := by
  rw [adj_D,neg_neg]

theorem D_cancel (n : ℤ) (g : H) : D (-n) (D n g) = g := by
  rw [← D_add,neg_add_cancel,D_zero]

theorem D_cancel' (n : ℤ) (g : H) : D n (D (-n) g) = g := by
  rw [← D_add,add_neg_cancel,D_zero]

/-- Equality of orthogonal complements of the dilated core and the enlarged core. -/
theorem D_perp_core (f : H) (n : ℤ) (g : H) : D n g ∈ (below f n)ᗮ ↔ g ∈ (core f)ᗮ := by
  rw [mem_orthogonal,mem_orthogonal]
  constructor
  · intro h x hx
    simpa only [LinearIsometry.inner_map_map] using h (D n x) ((D_core f n x).mpr hx)
  · intro h x hx
    have hh := h (D (-n) x) ((D_core f n _).mp (by rwa [D_cancel']))
    rwa [adj_D,neg_neg] at hh

/-- Single-step splitting criterion. -/
structure Splitting (K : Submodule ℂ H) (g : H) : Prop where
  onb : Orthonormal ℂ (fun k => M k g)
  detail : ∀ k, M k g ∈ Kᗮ
  step : ∀ v, D (-1) v ∈ Kᗮ ↔ v ∈ Kᗮ ∧ ∀ k, ⟪M k g,v⟫_ℂ = 0

namespace Splitting

variable {K : Submodule ℂ H} [K.HasOrthogonalProjection] {g : H} (h : Splitting K g)
include h

theorem down (x : H) (hx : x ∈ K ∨ ∃ k, x = M k g) : D (-1) x ∈ K := by
  have hh : D (-1) x ∈ Kᗮᗮ := by
    rw [mem_orthogonal]
    intro y hy
    have hy' := (h.step (D 1 y)).mp (by rwa [D_cancel])
    rw [← adj_D]
    rcases hx with hx|⟨k,rfl⟩
    · exact inner_left_of_mem_orthogonal hx hy'.1
    · exact inner_eq_zero_symm.mp (hy'.2 k)
  rwa [orthogonal_orthogonal] at hh

theorem low_mem (k : ℤ) (j : ℤ) (hj : j < 0) : D j (M k g) ∈ K := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, j = -((n:ℤ)+1) := ⟨(-j-1).toNat,by omega⟩
  clear hj
  induction n with
  | zero => simpa using h.down (M k g) (Or.inr ⟨k,rfl⟩)
  | succ n ih =>
    rw [show -((↑(n+1 : ℕ) : ℤ)+1) = -1 + -((n:ℤ)+1) by omega,D_add]
    exact h.down _ (Or.inl ih)

theorem up (x : H) (hx : x ∈ K) (he : ∀ k, ⟪M k g,D 1 x⟫_ℂ = 0) :
    D 1 x ∈ K := by
  let y := D 1 x - K.starProjection (D 1 x)
  have hy : y ∈ Kᗮ := K.sub_starProjection_mem_orthogonal _
  have hh : D (-1) y ∈ Kᗮ := by
    apply (h.step _).mpr
    refine ⟨hy, fun k => ?_⟩
    rw [show y = _ from rfl,inner_sub_right, he, inner_left_of_mem_orthogonal
      (K.starProjection_apply_mem _) (h.detail k),sub_zero]
  have hm : D (-1) y ∈ K := by
    dsimp only [y]
    rw [map_sub,D_cancel]
    exact K.sub_mem hx (h.down _ (Or.inl (K.starProjection_apply_mem _)))
  have hz : D (-1) y = 0 := Submodule.disjoint_def.mp K.orthogonal_disjoint _ hm hh
  have hz' : y = 0 := (D (-1)).injective (hz.trans (map_zero _).symm)
  exact starProjection_eq_self_iff.mp (sub_eq_zero.mp hz').symm

theorem different_scales {i j : ℤ} (hij : i < j) (k l : ℤ) :
    ⟪system g (i,k), system g (j,l)⟫_ℂ = 0 := by
  rw [system_eq,system_eq,D_adj j,← D_add]
  exact inner_right_of_mem_orthogonal (h.low_mem _ _ (by omega)) (h.detail _)

theorem orthonormal : Orthonormal ℂ (system g) := by
  rw [orthonormal_iff_ite]
  rintro ⟨i,k⟩ ⟨j,l⟩
  rcases lt_trichotomy i j with hh|rfl|hh
  · rw [ite_eq_right (by simp [hh.ne])]
    exact h.different_scales hh _ _
  · rw [system_eq,system_eq,LinearIsometry.inner_map_map]
    simpa using orthonormal_iff_ite.mp h.onb k l
  · rw [ite_eq_right (by simp [hh.ne'])]
    exact inner_eq_zero_symm.mp (h.different_scales hh _ _)

theorem perp_eq (hi : ∀ x : H, (∀ n : ℕ, D (n:ℤ) x ∈ K) → x = 0) :
    (core g)ᗮ = Kᗮ := by
  apply le_antisymm
  · intro v hv
    let x := K.starProjection v
    have hx : x ∈ K := K.starProjection_apply_mem _
    have hz : x = 0 := by
      apply hi
      intro n
      induction n with
      | zero => simpa using hx
      | succ n ih =>
        rw [Int.natCast_succ,add_comm,D_add]
        apply h.up _ ih
        intro k
        rw [← D_add,D_adj, show x = K.starProjection v from rfl,
          ← inner_starProjection_left_eq_right,starProjection_eq_self_iff.mpr (h.low_mem _ _ (by omega))]
        exact (below_perp _ _ _).mp hv (_,k) (show -(1+(n:ℤ)) < 0 by omega)
    exact (starProjection_apply_eq_zero_iff K).mp hz
  · intro v hv
    apply (below_perp _ _ _).mpr
    rintro ⟨j,k⟩ hj
    exact inner_right_of_mem_orthogonal (h.low_mem _ _ hj) hv

theorem reconstruct (hi : ∀ x : H, (∀ n : ℕ, D (n:ℤ) x ∈ K) → x = 0)
    (hd : ∀ x : H, (∀ n : ℕ, D (-(n:ℤ)) x ∈ Kᗮ) → x = 0) :
    BasisFor g ∧ core g = K := by
  have he := h.perp_eq hi
  have ht : (span ℂ (range (system g)))ᗮ = ⊥ := by
    apply eq_bot_iff.mpr
    intro x hx
    rw [perp_span] at hx
    change x = 0
    apply hd
    intro n
    induction n with
    | zero =>
      rw [Int.natCast_zero, neg_zero, D_zero, ← he]
      exact (below_perp _ _ _).mpr fun i _ => hx _ (mem_range_self i)
    | succ n ih =>
      rw [Int.natCast_succ, add_comm, neg_add, D_add, h.step]
      refine ⟨ih,fun k => ?_⟩
      rw [← adj_D]
      exact hx _ ⟨((n:ℤ),k),rfl⟩
  refine ⟨⟨HilbertBasis.mkOfOrthogonalEqBot h.orthonormal ht,
    HilbertBasis.coe_mkOfOrthogonalEqBot _ _⟩, ?_⟩
  rw [← orthogonal_orthogonal (core g),he,orthogonal_orthogonal]

end Splitting
end Wavelets
