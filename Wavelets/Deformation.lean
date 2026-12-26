module

public import Wavelets.Initial
public import Wavelets.Moving
public import Wavelets.Limit
public import Wavelets.Intersection
public import Wavelets.FiniteMSF

/-!
# From a wavelet to an MSF wavelet in its own dimension class

Move the two nested range functions together. The dilation relation passes
to the endpoint by convergence of the projections. The missing direction
generates the detail space at every time, including the endpoint.
-/

@[expose] public section
noncomputable section
namespace Wavelets

open MeasureTheory Submodule Filter Set Topology FourierTransform
open scoped FourierTransform InnerProductSpace ENNReal NNReal unitInterval
open Fiber (base fiberize Sections)

theorem move_limit (A : Fiber.Field ℝ) (J : Bundle) [∀ ξ, FiniteDimensional ℂ (J ξ)] (ξ : ℝ) :
    Tendsto (fun n : ℕ => (move A J (↑(n:ℝ≥0)) ξ).starProjection) atTop
      (𝓝 (move A J ∞ ξ).starProjection) := by
  simp_rw [fun r => Fiber.projection_congr (move_coe A J r ξ),
    Fiber.projection_congr (move_top A J ξ)]
  exact ((A.w ξ).projection_limit (J ξ)).comp tendsto_natCast_atTop_atTop

theorem move_projectable (A : Fiber.Field ℝ) (t : ℝ≥0∞) : Projectable (move A A.J t) := by
  have hf (r : ℝ≥0) : Projectable (move A A.J r) := by
    intro y hy
    simp_rw [fun ξ => Fiber.projection_congr (move_coe A A.J r ξ)]
    exact A.measurable_projection (i := id) (t := fun _ => r) measurable_id measurable_const hy
  induction t using ENNReal.recTopCoe with
  | coe r => exact hf r
  | top =>
    intro y hy
    apply stronglyMeasurable_of_tendsto atTop (fun n : ℕ => hf (↑n) y hy)
    rw [tendsto_pi_nhds]
    intro ξ
    exact Fiber.tendsto_apply (move_limit A A.J ξ) tendsto_const_nhds

theorem enlarged_projectable (A : Fiber.Field ℝ) (t : ℝ≥0∞) :
    Projectable (move A (enlarged A) t) := by
  intro y hy
  have hu : StronglyMeasurable (A.vector t) :=
    A.measurable_vector.comp_measurable (measurable_const.prodMk measurable_id)
  have hp := move_projectable A t
  simp_rw [fun ξ => Fiber.projection_congr (move_detail A t ξ).2,
    Fiber.projection_update, add_apply]
  exact (hp y hy).add (Fiber.stronglyMeasurable_projected_line (hu.sub (hp _ hu)) hy)

variable {f : H} {A : Fiber.Field ℝ}

theorem Realizes.move_step (h : Realizes f A) (t : ℝ≥0∞) (g : H) :
    D 1 g ∈ (sections (move A (enlarged A) t))ᗮ ↔ g ∈ (sections (move A A.J t))ᗮ := by
  have hf (r : ℝ≥0) (v : H) : D 1 v ∈ (sections (move A (enlarged A) r))ᗮ ↔
      v ∈ (sections (move A A.J r))ᗮ := by
    rw [(enlarged_projectable A r).projects.perp, (move_projectable A r).projects.perp]
    simp only [move_coe]
    exact h.finite_step r v
  induction t using ENNReal.recTopCoe with
  | coe r => exact hf r g
  | top =>
    exact dilation_limit (fun n => move A A.J (↑(n : ℝ≥0)))
      (fun n => move A (enlarged A) (↑(n : ℝ≥0))) _ _
      (fun _ => move_projectable A _) (fun _ => enlarged_projectable A _)
      (move_projectable A ∞) (enlarged_projectable A ∞)
      (move_limit A A.J) (move_limit A (enlarged A)) (fun n => hf n) g

theorem Realizes.splitting (h : Realizes f A) (t : ℝ≥0∞) (g : H)
    (hv : ⇑(fiberize g) =ᵐ[base] A.vector t) :
    Splitting (sections (move A A.J t)) g := by
  have hp := (move_projectable A t).projects
  refine ⟨(modulation_onb g).mpr ?_, ?_, ?_⟩
  · filter_upwards [hv] with ξ hξ
    rw [hξ,A.vector_norm]
  · intro k
    apply (hp.perp _).mpr
    filter_upwards [fiberize_M k g,hv] with ξ hm hξ
    rw [hm,hξ]
    exact smul_mem _ _ (move_detail A t ξ).1
  · intro v
    have he := h.move_step t (D (-1) v)
    rw [D_cancel'] at he
    rw [← he, (enlarged_projectable A t).projects.perp, hp.perp,
      modulation_orthogonal, ← eventually_and]
    apply eventually_congr
    filter_upwards [hv] with ξ hξ
    rw [(move_detail A t ξ).2, ← inf_orthogonal, mem_inf,
      mem_orthogonal_singleton_iff_inner_right, hξ]

/-- Every time slice is a genuine wavelet and its negative-scale core has
the specified moved range function. -/
theorem Realizes.wavelet (h : Realizes f A) (hf : BasisFor f) (s : I) :
    A.signal s ∈ W ∧ Projects (core (𝓕 (A.signal s))) (move A A.J (Fiber.clock s)) := by
  let t := Fiber.clock s
  let g : H := 𝓕 (A.signal s)
  have hv : ⇑(fiberize g) =ᵐ[base] A.vector t := by
    filter_upwards [Fiber.fiberize_apply g,A.signal_apply s] with ξ h₁ h₂
    exact lp.ext (funext fun k => (h₁ k).trans (h₂ k))
  have hp := (move_projectable A t).projects
  have hi (x : H) (hx : ∀ n : ℕ, D (n:ℤ) x ∈ sections (move A A.J t)) : x = 0 :=
    intersection (J := move A A.J t) (ae_of_all _ fun _ => inferInstance)
      (fun n => mem_sections.mp (hx n))
  have hd (x : H) (hx : ∀ n : ℕ, D (-(n:ℤ)) x ∈ (sections (move A A.J t))ᗮ) : x = 0 := by
    apply Fiber.density f x hf A.J h.proj (move A A.J t) _ (fun n => (hp.perp _).mp (hx n))
    filter_upwards [h.order_eq] with ξ he
    exact move_match A t (by rw [he,Fiber.ordering_zero])
  obtain ⟨hg,he⟩ := (h.splitting t g hv).reconstruct hi hd
  refine ⟨(mem_W_iff _).mpr hg,?_⟩
  change Projects (core g) (move A A.J t)
  intro v
  rw [Fiber.projection_congr he]
  exact hp v

theorem deformation {ψ : H} (hψ : ψ ∈ W) :
    ∃ χ ∈ MSF, JoinedIn (Wd (dimension ψ)) ψ χ := by
  have hf := (mem_W_iff _).mp hψ
  obtain ⟨A,hA⟩ := hf.realization
  have h₀ : A.signal 0 = ψ := by
    apply A.signal_start
    filter_upwards [Fiber.fiberize_apply (𝓕 ψ),hA.section_eq] with ξ e h
    intro k
    rw [← h]
    exact (e k).symm
  refine ⟨A.signal 1,A.signal_msf (hA.wavelet hf 1).1,⟨⟨A.signal,A.continuous_signal⟩,h₀,rfl⟩,?_⟩
  intro s
  obtain ⟨hw,hp⟩ := hA.wavelet hf s
  exact ⟨hw,equal_dimension hw hψ _ _ hp hA.proj (move_rank A _)⟩

end Wavelets
