module

public import Wavelets.PhaseDefs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
public import Mathlib.Topology.Path

/-! # Lifting paths of frequency sets to complex L²

The two endpoint phases are normalized everywhere, with value 1 at zeros. Periodicity of
the extensions is unnecessary for this lemma. Interpolation by the principal relative
argument gives the estimate from Section 4, including the coefficient π². No choice of
representatives simultaneously valid for uncountably many parameters is assumed.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology
open scoped unitInterval symmDiff ENNReal

namespace Wavelets

namespace Phase

/-- Extend an endpoint phase by assigning value 1 at zeros. -/
def unit (z : ℂ) : ℂ := Complex.exp (Complex.arg z * Complex.I)

@[simp] theorem norm_unit (z : ℂ) : ‖unit z‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

theorem unit_eq_of_norm_one {z : ℂ} (hz : ‖z‖ = 1) : unit z = z := by
  simpa [hz, unit] using Complex.norm_mul_exp_arg_mul_I z

/-- Follow the short arc between the two normalized endpoint values. -/
def arc (t : ℝ) (z w : ℂ) : ℂ :=
  unit z * Complex.exp (↑(t * Complex.arg (unit w / unit z)) * Complex.I)

@[simp] theorem norm_arc (t : ℝ) (z w : ℂ) : ‖arc t z w‖ = 1 := by
  rw [arc, norm_mul, norm_unit, Complex.norm_exp_ofReal_mul_I, one_mul]

@[simp] theorem arc_zero (z w : ℂ) : arc 0 z w = unit z := by simp [arc]

@[simp] theorem arc_one (z w : ℂ) : arc 1 z w = unit w := by
  have hn : unit z ≠ 0 := norm_ne_zero_iff.mp (by simp)
  have he : ‖unit w / unit z‖ = 1 := by simp
  rw [arc, one_mul, ← unit, unit_eq_of_norm_one he, mul_div_cancel₀ _ hn]

theorem norm_arc_sub_le (t s : ℝ) (z w : ℂ) :
    ‖arc t z w - arc s z w‖ ≤ |t - s| * Real.pi := by
  let b := Complex.arg (unit w / unit z)
  have h : arc t z w = arc s z w * Complex.exp (Complex.I * ↑((t - s) * b)) := by
    unfold arc
    rw [mul_assoc, ← Complex.exp_add]
    congr 2
    dsimp [b]
    push_cast
    ring
  rw [h, ← mul_sub_one, norm_mul, norm_arc, one_mul]
  apply Real.norm_exp_I_mul_ofReal_sub_one_le.trans
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_left (Complex.abs_arg_le_pi _) (abs_nonneg _)

local notation "H" => Lp ℂ 2 (volume : Measure ℝ)

variable {E : I → Set ℝ} {f g : H}

/-- A pointwise representative of the interpolated frequency-side path. -/
def sample (E : I → Set ℝ) (f g : H) (t : I) : ℝ → ℂ :=
  (E t).indicator (fun x => arc t (f x) (g x))

theorem sample_measurable (hE : ∀ t, MeasurableSet (E t)) (f g : H) (t : I) :
    Measurable (sample E f g t) := by
  have hf : Measurable (fun x => unit (f x)) :=
    ((Lp.stronglyMeasurable f).measurable.carg.complex_ofReal.mul_const _).cexp
  have hg : Measurable (fun x => unit (g x)) :=
    ((Lp.stronglyMeasurable g).measurable.carg.complex_ofReal.mul_const _).cexp
  exact (hf.mul ((((hg.div hf).carg.const_mul (t : ℝ)).complex_ofReal.mul_const _).cexp)).indicator
    (hE t)

theorem norm_sample (E : I → Set ℝ) (f g : H) (t : I) (x : ℝ) :
    ‖sample E f g t x‖ = (E t).indicator (fun _ => (1 : ℝ)) x := by
  by_cases hx : x ∈ E t <;> simp [sample, hx]

theorem sample_memLp (hE : ∀ t, MeasurableSet (E t)) (hv : ∀ t, volume (E t) = 1)
    (f g : H) (t : I) : MemLp (sample E f g t) 2 volume := by
  have h : volume (E t) ≠ ∞ := by simp [hv]
  exact (memLp_indicator_const 2 (hE t).nullMeasurableSet (1 : ℝ) (Or.inr h)).mono'
    (sample_measurable hE f g t).aestronglyMeasurable
    (ae_of_all _ fun x => (norm_sample E f g t x).le)

theorem sample_zero (hf : HasModulus f (E 0)) (g : H) : sample E f g 0 =ᵐ[volume] f := by
  filter_upwards [hf] with x hx
  by_cases h : x ∈ E 0
  · rw [Set.indicator_of_mem h] at hx
    simp [sample, h, unit_eq_of_norm_one hx]
  · rw [Set.indicator_of_notMem h, norm_eq_zero] at hx
    simp [sample, h, hx]

theorem sample_one (hg : HasModulus g (E 1)) (f : H) : sample E f g 1 =ᵐ[volume] g := by
  filter_upwards [hg] with x hx
  by_cases h : x ∈ E 1
  · rw [Set.indicator_of_mem h] at hx
    simp [sample, h, unit_eq_of_norm_one hx]
  · rw [Set.indicator_of_notMem h, norm_eq_zero] at hx
    simp [sample, h, hx]

theorem sample_sub_sq_le (E : I → Set ℝ) (f g : H) (t s : I) (x : ℝ) :
    ‖sample E f g t x - sample E f g s x‖ ^ 2 ≤
      (E t ∆ E s).indicator (fun _ => (1 : ℝ)) x +
        (E t).indicator (fun _ => Real.pi ^ 2 * ((t : ℝ) - s) ^ 2) x := by
  by_cases ht : x ∈ E t <;> by_cases hs : x ∈ E s
  · simp [sample, Set.mem_symmDiff, ht, hs]
    simpa only [mul_pow, sq_abs, mul_comm (Real.pi ^ 2)] using
      pow_le_pow_left₀ (norm_nonneg _) (norm_arc_sub_le t s (f x) (g x)) 2
  · simp [sample, Set.mem_symmDiff, ht, hs]
    positivity
  · simp [sample, Set.mem_symmDiff, ht, hs]
  · simp [sample, Set.mem_symmDiff, ht, hs]

/-- Integrating the pointwise estimate gives the sharp coefficient of the
phase term, independently of the size of the union of all intermediate sets. -/
theorem norm_sub_sq_le (hE : ∀ t, MeasurableSet (E t)) (hv : ∀ t, volume (E t) = 1)
    (f g : H) (t s : I) {u v : H} (hu : ⇑u =ᵐ[volume] sample E f g t)
    (hw : ⇑v =ᵐ[volume] sample E f g s) :
    ‖u - v‖ ^ 2 ≤ (volume (E t ∆ E s)).toReal + Real.pi ^ 2 * ((t : ℝ) - s) ^ 2 := by
  have hfin : ∀ r, volume (E r) ≠ ∞ := by simp [hv]
  have hΔ := (hE t).symmDiff (hE s)
  have h₁ := (integrableOn_const (C := (1 : ℝ))
    (measure_symmDiff_ne_top (hfin t) (hfin s))).integrable_indicator hΔ
  have h₂ := (integrableOn_const (C := Real.pi ^ 2 * ((t : ℝ) - s) ^ 2)
    (hfin t)).integrable_indicator (hE t)
  calc
    ‖u - v‖ ^ 2 = ∫ x, ‖(u - v) x‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      simp_rw [real_inner_self_eq_norm_sq]
    _ ≤ ∫ x, (E t ∆ E s).indicator (fun _ => (1 : ℝ)) x +
        (E t).indicator (fun _ => Real.pi ^ 2 * ((t : ℝ) - s) ^ 2) x := by
      apply integral_mono_of_nonneg (ae_of_all _ fun x => sq_nonneg _) (h₁.add h₂)
      filter_upwards [Lp.coeFn_sub u v, hu, hw] with x hx hx₁ hx₂
      rw [hx, Pi.sub_apply, hx₁, hx₂]
      exact sample_sub_sq_le E f g t s x
    _ = _ := by
      rw [integral_add h₁ h₂, integral_indicator_const _ hΔ, integral_indicator_const _ (hE t)]
      simp [measureReal_def, hv]

end Phase

open Phase

/-- Lift a symmetric-difference continuous path of measurable unit-measure sets to
an L² path with arbitrary prescribed endpoint phases, with the explicit continuity
estimate of Section 4. -/
theorem phase_lift_estimate {E : I → Set ℝ} (hE : ∀ t, MeasurableSet (E t))
    (hvol : ∀ t, volume (E t) = 1)
    (hc : ∀ s, Tendsto (fun t => volume (E t ∆ E s)) (𝓝 s) (𝓝 0))
    {f g : Lp ℂ 2 (volume : Measure ℝ)} (hf : HasModulus f (E 0)) (hg : HasModulus g (E 1)) :
    ∃ γ : Path f g, (∀ t : I, HasModulus (γ t) (E t)) ∧ ∀ t s : I,
      ‖γ t - γ s‖ ^ 2 ≤ (volume (E t ∆ E s)).toReal + Real.pi ^ 2 * ((t : ℝ) - s) ^ 2 := by
  let G := fun t : I => (sample_memLp hE hvol f g t).toLp (sample E f g t)
  have he (t : I) : ⇑(G t) =ᵐ[volume] sample E f g t :=
    (sample_memLp hE hvol f g t).coeFn_toLp
  have hb (t s : I) := norm_sub_sq_le hE hvol f g t s (he t) (he s)
  have hG : Continuous G := by
    refine continuous_iff_continuousAt.mpr fun s => tendsto_iff_norm_sub_tendsto_zero.mpr ?_
    have hΔ : Tendsto (fun t => (volume (E t ∆ E s)).toReal) (𝓝 s) (𝓝 0) := by
      simpa only [ENNReal.toReal_zero, Function.comp_def] using
        (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (hc s)
    have hπ : Tendsto (fun t : I => Real.pi ^ 2 * ((t : ℝ) - s) ^ 2) (𝓝 s) (𝓝 0) := by
      have ht : Tendsto (fun t : I => (t : ℝ)) (𝓝 s) (𝓝 (s : ℝ)) :=
        continuous_subtype_val.continuousAt
      simpa using (((ht.sub_const (s : ℝ)).pow 2).const_mul (Real.pi ^ 2))
    have hlim := (hΔ.add hπ).sqrt
    rw [add_zero, Real.sqrt_zero] at hlim
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun _ => norm_nonneg _) (fun t => Real.le_sqrt_of_sq_le (hb t s))
  have h0 : G 0 = f := Lp.ext ((he 0).trans (sample_zero hf g))
  have h1 : G 1 = g := Lp.ext ((he 1).trans (sample_one hg f))
  refine ⟨⟨⟨G, hG⟩, h0, h1⟩, ?_, hb⟩
  intro t
  change HasModulus (G t) (E t)
  filter_upwards [he t] with x hx
  rw [hx, norm_sample]

/-- Every path of unit-measure sets continuous in symmetric difference admits a
continuous lift joining any prescribed pair of endpoint functions of these moduli. -/
theorem phase_lift {E : I → Set ℝ} (hE : ∀ t, MeasurableSet (E t))
    (hvol : ∀ t, volume (E t) = 1)
    (hc : ∀ s, Tendsto (fun t => volume (E t ∆ E s)) (𝓝 s) (𝓝 0))
    {f g : Lp ℂ 2 (volume : Measure ℝ)} (hf : HasModulus f (E 0)) (hg : HasModulus g (E 1)) :
    ∃ γ : Path f g, ∀ t : I, HasModulus (γ t) (E t) := by
  obtain ⟨γ, hγ, _⟩ := phase_lift_estimate hE hvol hc hf hg
  exact ⟨γ, hγ⟩

end Wavelets
