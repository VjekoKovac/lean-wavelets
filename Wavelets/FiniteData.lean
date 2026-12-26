module

public import Wavelets.FinitePath

/-!
# Choosing representatives on one common conull set

The data need satisfy the fiber assumptions only almost everywhere. On the
remaining measurable exceptional set we use a zero core, the zeroth axis
as detail vector, and the sinc weights at frequency 1/4.
-/

@[expose] public section

noncomputable section
namespace Wavelets.Fiber.Field

open Filter Topology MeasureTheory Submodule
open scoped ENNReal NNReal lp InnerProductSpace

theorem of_ae {J : ℝ → Submodule ℂ H} {v : ℝ → ℕ → H} {u : ℝ → H}
    (hv : ∀ n, StronglyMeasurable fun ξ => v ξ n) (hu : StronglyMeasurable u)
    (h : ∀ᵐ ξ ∂base, FiniteDimensional ℂ (J ξ) ∧ span ℂ (Set.range (v ξ)) = J ξ ∧
      ‖u ξ‖ = 1 ∧ u ξ ∈ (J ξ)ᗮ) :
    ∃ D : Field ℝ, ∀ᵐ ξ ∂base, D.J ξ = J ξ ∧ D.u ξ = u ξ ∧ D.σ ξ = ordering ξ ∧
      ∀ k, (D.w ξ).a k = symbol (ξ + k) := by
  classical
  obtain ⟨s, hs, hmeas, hnull⟩ := exists_measurable_superset_of_null
    (ae_iff.mp (regular_ae.and h))
  have hg (ξ : ℝ) (hξ : ξ ∉ s) : Regular ξ ∧ FiniteDimensional ℂ (J ξ) ∧
      span ℂ (Set.range (v ξ)) = J ξ ∧ ‖u ξ‖ = 1 ∧ u ξ ∈ (J ξ)ᗮ :=
    by_contra fun hn => hξ (hs hn)
  let a := s.piecewise (fun _ => (1 / 4 : ℝ)) id
  have ha : Measurable a := Measurable.piecewise hmeas measurable_const measurable_id
  have hr (ξ : ℝ) : Regular (a ξ) := by
    by_cases hξ : ξ ∈ s
    · norm_num [Regular, a, hξ]
    · simpa [a,hξ] using (hg ξ hξ).1
  let J' := s.piecewise (fun _ => (⊥ : Submodule ℂ H)) J
  let u' := s.piecewise (fun _ => axis 0) u
  let v' := s.piecewise (fun _ _ => (0 : H)) v
  have hJ' (ξ : ℝ) : FiniteDimensional ℂ (J' ξ) := by
    by_cases hξ : ξ ∈ s
    · rw [show J' ξ = ⊥ by simp [J',hξ]]
      infer_instance
    · rw [show J' ξ = J ξ by simp [J',hξ]]
      exact (hg ξ hξ).2.1
  have hg' (ξ : ℝ) : span ℂ (Set.range (v' ξ)) = J' ξ := by
    by_cases hξ : ξ ∈ s
    · simp [v',J',hξ]
    · simpa [v',J',hξ] using (hg ξ hξ).2.2.1
  have hn' (ξ : ℝ) : ‖u' ξ‖ = 1 := by
    by_cases hξ : ξ ∈ s
    · simp [u',hξ]
    · simpa [u',hξ] using (hg ξ hξ).2.2.2.1
  have ho' (ξ : ℝ) : u' ξ ∈ (J' ξ)ᗮ := by
    by_cases hξ : ξ ∈ s
    · simp [u',J',hξ]
    · simpa [u',J',hξ] using (hg ξ hξ).2.2.2.2
  have hv' (n : ℕ) : StronglyMeasurable fun ξ => v' ξ n := by
    have he : (fun ξ => v' ξ n) = s.piecewise (fun _ => (0 : H)) (fun ξ => v ξ n) := by
      funext ξ
      by_cases hξ : ξ ∈ s <;> simp [v',hξ]
    exact he.symm ▸ StronglyMeasurable.piecewise hmeas stronglyMeasurable_const (hv n)
  let D : Field ℝ :=
    { σ := fun ξ => ordering (a ξ)
      w := fun ξ => sincWeights (hr ξ)
      weights := fun k => symbol_continuous.measurable.comp (ha.add_const k)
      J := J'
      finite := hJ'
      v := v'
      generators := hv'
      generates := hg'
      u := u'
      measurable := StronglyMeasurable.piecewise hmeas stronglyMeasurable_const hu
      unit := hn'
      detail := ho' }
  refine ⟨D, ?_⟩
  have hs' : ∀ᵐ ξ ∂base, ξ ∉ s := ae_iff.mpr (by simpa using hnull)
  filter_upwards [hs'] with ξ hξ
  simp [D, J', u', a, hξ, sincWeights]

end Wavelets.Fiber.Field
