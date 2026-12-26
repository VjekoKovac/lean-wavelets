module

public import Wavelets.Operators
public import Wavelets.RangeDefs

/-! # Closed spans of wavelet scales
The complementary nonnegative scales carry integer modulation into themselves.
Only the negative coefficients survive projection onto the core.
-/

@[expose] public section
noncomputable section
namespace Wavelets

open MeasureTheory Submodule Filter Set
open scoped FourierTransform InnerProductSpace ENNReal

theorem perp_span {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    (s : Set X) (x : X) :
    x ∈ (span ℂ s)ᗮ ↔ ∀ y ∈ s, ⟪y,x⟫_ℂ = 0 := by
  constructor
  · intro hx y hy
    exact inner_right_of_mem_orthogonal (subset_span hy) hx
  · intro hx
    apply (mem_orthogonal _ _).mpr
    have hh : span ℂ s ≤ (ℂ ∙ x)ᗮ := span_le.mpr fun y hy =>
      mem_orthogonal_singleton_iff_inner_left.mpr (hx y hy)
    exact fun _ h => mem_orthogonal_singleton_iff_inner_left.mp (hh h)

theorem mem_closure_iff {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    [CompleteSpace X] (K : Submodule ℂ X) (x : X) :
    x ∈ K.topologicalClosure ↔ ∀ y ∈ Kᗮ, ⟪y,x⟫_ℂ = 0 := by
  rw [← orthogonal_orthogonal_eq_closure, mem_orthogonal]

theorem below_perp (f : H) (n : ℤ) (g : H) :
    g ∈ (below f n)ᗮ ↔ ∀ i : ℤ × ℤ, i.1 < n → ⟪system f i, g⟫_ℂ = 0 := by
  rw [below, orthogonal_closure, perp_span]
  exact forall_mem_image

theorem system_mem_below {f : H} {n : ℤ} {i : ℤ × ℤ} (h : i.1 < n) :
    system f i ∈ below f n :=
  le_topologicalClosure _ (subset_span (mem_image_of_mem _ h))

theorem below_mono (f : H) : Monotone (below f) :=
  fun _ _ hab => topologicalClosure_mono (span_mono (image_mono fun _ h => lt_of_lt_of_le h hab))

theorem shift_below (f : H) (n j : ℤ) (g : H) :
    D j g ∈ below f (n+j) ↔ g ∈ below f n := by
  have transport (m k : ℤ) (v : H) (hv : v ∈ below f m) : D k v ∈ below f (m+k) := by
    rw [below, mem_closure_iff] at hv ⊢
    intro w hw
    rw [← inner_conj_symm, adj_D, ← inner_conj_symm]
    simp only [starRingEnd_self_apply]
    apply hv
    rw [perp_span]
    rintro _ ⟨⟨a,b⟩,ha,rfl⟩
    change a < m at ha
    rw [← adj_D, system_eq, ← D_add, ← system_eq]
    exact (perp_span _ _).mp hw _ (mem_image_of_mem _ (show k+a < m+k by omega))
  refine ⟨fun h => ?_, transport n j g⟩
  simpa only [← D_add, neg_add_cancel, D_zero, add_neg_cancel_right] using
    transport (n+j) (-j) (D j g) h

theorem D_core (f : H) (n : ℤ) (g : H) : D n g ∈ below f n ↔ g ∈ core f := by
  simpa only [zero_add] using shift_below f 0 n g

namespace BasisFor

variable {f : H} (hf : BasisFor f)
include hf

theorem onb : Orthonormal ℂ (system f) := by
  obtain ⟨b,hb⟩ := hf
  rw [← hb]
  exact b.orthonormal

theorem total {v : H} (hv : ∀ i, ⟪system f i,v⟫_ℂ = 0) : v = 0 := by
  obtain ⟨b,hb⟩ := hf
  apply b.repr.injective
  apply lp.ext
  funext i
  rw [HilbertBasis.repr_apply_apply, hb, hv, map_zero]
  rfl

theorem high_perp {n : ℤ} {i : ℤ × ℤ} (hi : n ≤ i.1) :
    system f i ∈ (below f n)ᗮ := by
  rw [below_perp]
  exact fun j hj => hf.onb.inner_eq_zero fun h => (hj.trans_le hi).ne (congrArg Prod.fst h)

theorem below_iff (n : ℤ) (g : H) :
    g ∈ below f n ↔ ∀ i : ℤ × ℤ, n ≤ i.1 → ⟪system f i,g⟫_ℂ = 0 := by
  refine ⟨fun h _ hi => inner_left_of_mem_orthogonal h (hf.high_perp hi),fun h => ?_⟩
  let K := below f n
  have he : g - K.starProjection g = 0 := by
    apply hf.total
    intro i
    rcases lt_or_ge i.1 n with hi|hi
    · exact inner_right_of_mem_orthogonal (system_mem_below hi)
        (K.sub_starProjection_mem_orthogonal g)
    · rw [inner_sub_right, h i hi, inner_left_of_mem_orthogonal
        (K.starProjection_apply_mem g) (hf.high_perp hi), sub_zero]
  exact (sub_eq_zero.mp he).symm ▸ K.starProjection_apply_mem g

theorem si (n : ℤ) (hn : 0 ≤ n) : SI (below f n) := by
  intro l g hg
  rw [hf.below_iff] at hg ⊢
  rintro ⟨a,b⟩ hab
  change n ≤ a at hab
  lift a to ℕ using hn.trans hab
  change ⟪_,M l g⟫_ℂ = _
  rw [← neg_neg l, ← adj_M, M_system]
  exact hg _ hab

theorem proj_commute (l : ℤ) (g : H) :
    (core f).starProjection (M l g) = M l ((core f).starProjection g) := by
  have h := hf.si 0 le_rfl
  apply eq_starProjection_of_mem_orthogonal
  · exact h l _ ((core f).starProjection_apply_mem _)
  · rw [← map_sub, mem_orthogonal']
    intro v hv
    rw [adj_M]
    exact inner_left_of_mem_orthogonal (h (-l) _ hv) ((core f).sub_starProjection_mem_orthogonal g)

theorem projected_energy (g : H) : lowEnergy f g = ‖(core f).starProjection g‖ₑ ^ 2 := by
  obtain ⟨b,hb⟩ := hf
  let P := (core f).starProjection
  have ht : ‖P g‖ₑ ^ 2 = ∑' i : ℤ × ℤ, ‖⟪system f i,P g⟫_ℂ‖ₑ ^ 2 := by
    have hs : HasSum (fun i => ‖b.repr (P g) i‖ ^ 2) (‖P g‖ ^ 2) := by
      simpa only [ENNReal.toReal_ofNat, Real.rpow_two, LinearIsometryEquiv.norm_map] using
        lp.hasSum_norm (by simp : 0 < (2 : ENNReal).toReal) (b.repr (P g))
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _) 2, ← hs.tsum_eq,
      ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hs.summable]
    exact tsum_congr fun i => by
      rw [HilbertBasis.repr_apply_apply, hb, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  let e : ℕ × ℤ → ℤ × ℤ := fun i => (negative i.1,i.2)
  have he : Function.Injective e := by
    rintro ⟨a,b⟩ ⟨c,d⟩ h
    simp [e, negative] at h
    exact Prod.ext h.1 h.2
  have hsub : Function.support (fun i => ‖⟪system f i,P g⟫_ℂ‖ₑ ^ 2) ⊆ range e := by
    rintro ⟨a,b'⟩ h
    have ha : a < 0 := by
      by_contra! hle
      have hh := inner_left_of_mem_orthogonal ((core f).starProjection_apply_mem g)
        (BasisFor.high_perp (f := f) ⟨b,hb⟩ (i := (a,b')) hle)
      exact h (by change ‖⟪system f (a,b'),(core f).starProjection g⟫_ℂ‖ₑ ^ 2 = 0; simp [hh])
    exact ⟨⟨(-a-1).toNat,b'⟩, Prod.ext (show -((↑(-a-1).toNat : ℤ)+1) = a by omega) rfl⟩
  change lowEnergy f g = ‖P g‖ₑ ^ 2
  rw [ht, ← he.tsum_eq hsub, ENNReal.tsum_prod']
  apply tsum_congr
  intro j
  apply tsum_congr
  intro k
  have hm : system f (e (j,k)) ∈ core f :=
    system_mem_below (show -((j:ℤ)+1) < 0 by omega)
  change ‖⟪system f (e (j,k)),g⟫_ℂ‖ₑ ^ 2 = ‖⟪system f (e (j,k)), (core f).starProjection g⟫_ℂ‖ₑ ^ 2
  rw [← inner_starProjection_left_eq_right, starProjection_eq_self_iff.mpr hm]

theorem energy_invariant (g : H) (l : ℤ) :
    lowEnergy f (modulate l g) = lowEnergy f g := by
  rw [hf.projected_energy, hf.projected_energy, ← M_apply, hf.proj_commute, ← ofReal_norm,
    LinearIsometry.norm_map, ofReal_norm]

end BasisFor
end Wavelets
