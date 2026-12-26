module

public import Wavelets.FinitePivot
public import Wavelets.FiniteProjection
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Diagonal weights on a wavelet fiber

The strong continuity of the diagonal flow and convergence of scaled
triangular columns in the norm of the full sequence space. Both follow
from the dominated convergence theorem for series (mathlib's Tannery
theorem). No common bound on fiber dimension or uniform gap between
weights is used.
-/

@[expose] public section

noncomputable section
namespace Wavelets.Fiber

open Filter Topology Submodule Module
open scoped NNReal lp InnerProductSpace

/-- Dominated convergence for vectors in complex sequence space. -/
theorem tendsto_of_dominated {α : Type*} {l : Filter α} [l.NeBot]
    {x : α → H} {y : H} (v : H)
    (h : ∀ i, Tendsto (fun t => x t i) l (𝓝 (y i)))
    (hb : ∀ t i, ‖x t i‖ ≤ ‖v i‖) : Tendsto x l (𝓝 y) := by
  have hs : Summable (fun i => ‖v i‖ ^ 2) := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
      (lp.hasSum_norm (by simp : 0 < (2 : ENNReal).toReal) v).summable
  have hu : Tendsto (fun t => ∑' i, ‖x t i - y i‖ ^ 2) l (𝓝 (∑' _ : ℤ, (0 : ℝ))) := by
    apply tendsto_tsum_of_dominated_convergence (hs.mul_left 4)
    · intro i
      simpa using (((h i).sub (tendsto_const_nhds (x := y i))).norm.pow 2)
    · refine Eventually.of_forall fun t i => ?_
      have hy : ‖y i‖ ≤ ‖v i‖ := le_of_tendsto (h i).norm (Eventually.of_forall fun s => hb s i)
      have hd : ‖x t i - y i‖ ≤ 2 * ‖v i‖ := by
        rw [two_mul]
        exact (norm_sub_le _ _).trans (add_le_add (hb t i) hy)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      refine (pow_le_pow_left₀ (norm_nonneg _) hd 2).trans_eq ?_
      rw [mul_pow]
      norm_num
  have hn (t) : ‖x t - y‖ ^ 2 = ∑' i, ‖x t i - y i‖ ^ 2 := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two, lp.coeFn_sub, Pi.sub_apply] using
      lp.norm_rpow_eq_tsum (by simp : 0 < (2 : ENNReal).toReal) (x t - y)
  simp_rw [← hn, tsum_zero] at hu
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hu.sqrt

/-- Coordinate vector at integer label `k`. -/
def axis (k : ℤ) : H := lp.single 2 k 1

@[simp] theorem axis_self (k : ℤ) : axis k k = 1 := lp.single_apply_self _ _ _

theorem axis_other {k j : ℤ} (h : j ≠ k) : axis k j = 0 := lp.single_apply_ne _ _ _ h

@[simp] theorem norm_axis (k : ℤ) : ‖axis k‖ = 1 := by
  unfold axis
  rw [lp.norm_single (by norm_num), norm_one]

variable {σ : ℕ ≃ ℤ}

theorem axis_triangular (σ : ℕ ≃ ℤ) (p : ℕ) : Triangular σ p (axis (σ p)) :=
  ⟨axis_self _, fun _ h => axis_other (σ.injective.ne h.ne)⟩

/-- Positive diagonal weights with a specified descending order of labels. -/
structure Weights (σ : ℕ ≃ ℤ) where
  a : ℤ → ℝ
  pos : ∀ k, 0 < a k
  bound : ∀ k, a k ≤ 1
  anti : StrictAnti (a ∘ σ)

namespace Weights

variable (w : Weights σ)

theorem component_le (t : ℝ≥0) (k : ℤ) (z : ℂ) :
    ‖((w.a k ^ (t : ℝ) : ℝ) : ℂ) * z‖ ≤ ‖z‖ := by
  rw [norm_mul, Complex.norm_of_nonneg (Real.rpow_nonneg (w.pos k).le _)]
  exact mul_le_of_le_one_left (norm_nonneg _) (Real.rpow_le_one (w.pos k).le (w.bound k) t.2)

/-- The positive diagonal flow at finite nonnegative real time. -/
def flow (t : ℝ≥0) : H →ₗ[ℂ] H where
  toFun x := ⟨fun k => ((w.a k ^ (t : ℝ) : ℝ) : ℂ) * x k,
    (lp.memℓp x).mono' fun k => w.component_le t k (x k)⟩
  map_add' x y := by
    apply lp.ext
    exact funext fun _ => mul_add _ _ _
  map_smul' c x := by
    apply lp.ext
    exact funext fun _ => mul_left_comm _ _ _

theorem flow_apply (t : ℝ≥0) (x : H) (k : ℤ) :
    w.flow t x k = ((w.a k ^ (t : ℝ) : ℝ) : ℂ) * x k := rfl

theorem flow_contracts (t : ℝ≥0) (x : H) : ‖w.flow t x‖ ≤ ‖x‖ :=
  lp.norm_mono (by norm_num) fun k => w.component_le t k (x k)

theorem flow_injective (t : ℝ≥0) : Function.Injective (w.flow t) := by
  intro x y he
  refine lp.ext (funext fun k => ?_)
  have h := congrArg (fun u : H => u k) he
  have hn : ((w.a k ^ (t : ℝ) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos (w.pos k) _).ne'
  exact mul_left_cancel₀ hn h

@[simp] theorem flow_zero : w.flow 0 = LinearMap.id := by
  apply LinearMap.ext
  intro x
  apply lp.ext
  funext k
  simp [flow_apply]

theorem continuous_flow (x : H) : Continuous (fun t => w.flow t x) := by
  rw [continuous_iff_continuousAt]
  intro t
  refine tendsto_of_dominated x (fun k => ?_) (fun s k => w.component_le s k (x k))
  exact ((((Real.continuous_const_rpow (w.pos k).ne').comp
    NNReal.continuous_coe).tendsto t).ofReal.mul_const (x k))

/-- The diagonal orbit of a vector divided by the weight at position `p`. -/
def scaled (p : ℕ) (x : H) (t : ℝ≥0) : H :=
  ((w.a (σ p) ^ (t : ℝ) : ℝ) : ℂ)⁻¹ • w.flow t x

theorem scaled_apply (p : ℕ) (x : H) (t : ℝ≥0) (k : ℤ) :
    w.scaled p x t k = (((w.a k / w.a (σ p)) ^ (t : ℝ) : ℝ) : ℂ) * x k := by
  rw [Real.div_rpow (w.pos k).le (w.pos _).le, Complex.ofReal_div, div_eq_inv_mul, mul_assoc]
  rfl

theorem continuous_scaled (p : ℕ) (x : H) : Continuous (w.scaled p x) := by
  have hs : Continuous (fun t : ℝ≥0 => ((w.a (σ p) ^ (t : ℝ) : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp
      ((Real.continuous_const_rpow (w.pos _).ne').comp NNReal.continuous_coe)
  exact (hs.inv₀ (fun t => Complex.ofReal_ne_zero.mpr
    (Real.rpow_pos_of_pos (w.pos _) _).ne')).smul (w.continuous_flow x)

variable {p : ℕ} {x : H}

theorem scaled_triangular (hx : Triangular σ p x) (t : ℝ≥0) :
    Triangular σ p (w.scaled p x t) := by
  constructor
  · rw [scaled_apply, div_self (w.pos _).ne', Real.one_rpow, Complex.ofReal_one, one_mul, hx.1]
  · intro j hj
    rw [scaled_apply, hx.2 _ hj, mul_zero]

/-- Norm limit of the scaled column at infinite time. -/
theorem scaled_tendsto (hx : Triangular σ p x) :
    Tendsto (w.scaled p x) atTop (𝓝 (axis (σ p))) := by
  apply tendsto_of_dominated x
  · intro k
    obtain ⟨j, rfl⟩ := σ.surjective k
    rcases lt_trichotomy j p with hj | rfl | hj
    · simp_rw [scaled_apply, hx.2 _ hj, mul_zero, axis_other (σ.injective.ne hj.ne)]
      exact tendsto_const_nhds
    · simp_rw [fun t => (w.scaled_triangular hx t).1, axis_self]
      exact tendsto_const_nhds
    · have hlt : w.a (σ j) / w.a (σ p) < 1 := (div_lt_one (w.pos _)).mpr (w.anti hj)
      have hpos := div_pos (w.pos (σ j)) (w.pos (σ p))
      have ht : Tendsto (fun t : ℝ≥0 => (t : ℝ)) atTop atTop :=
        NNReal.tendsto_coe_atTop.mpr tendsto_id
      have hz := (tendsto_rpow_atTop_of_base_lt_one _
        (neg_one_lt_zero.trans hpos) hlt).comp ht
      simp_rw [scaled_apply, axis_other (σ.injective.ne hj.ne')]
      simpa using hz.ofReal.mul_const (x (σ j))
  · intro t k
    obtain ⟨j, rfl⟩ := σ.surjective k
    rw [scaled_apply]
    rcases lt_or_ge j p with hj | hj
    · simp [hx.2 _ hj]
    have hn := (div_pos (w.pos (σ j)) (w.pos (σ p))).le
    rw [norm_mul, Complex.norm_of_nonneg (Real.rpow_nonneg hn _)]
    apply mul_le_of_le_one_left (norm_nonneg _)
    exact Real.rpow_le_one hn ((div_le_one (w.pos _)).mpr (w.anti.antitone hj)) t.2

end Weights
end Wavelets.Fiber
