/-
Parts adapted from Tau Ceti, copyright (c) 2026 The Tau Ceti contributors.
Released under Apache 2.0. See NOTICE for the original sources and changes.
-/
module

public import Wavelets.Definitions
public import Mathlib.Analysis.Fourier.AddCircle

/-! # The unitary action on time and frequency
The operations below are on equivalence classes. Pointwise statements hold a.e.
Normalization is expressed using the square root of the positive dilation factor.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter
open scoped FourierTransform SchwartzMap InnerProductSpace

namespace Wavelets

theorem qmp {a : ℝ} (ha : a ≠ 0) :
    QuasiMeasurePreserving (fun x : ℝ => a * x) volume volume :=
  Measure.quasiMeasurePreserving_smul volume ha

/-- Integer translation, specialized to complex L² from Tau Ceti's translateLp. -/
def shift (k : ℤ) : H →ₗᵢ[ℂ] H :=
  Lp.compMeasurePreservingₗᵢ ℂ _ (measurePreserving_sub_right volume (k : ℝ))

theorem shift_apply (k : ℤ) (f : H) :
    ⇑(shift k f) =ᵐ[volume] fun x => f (x - (k : ℝ)) :=
  Lp.coeFn_compMeasurePreserving f (measurePreserving_sub_right volume (k : ℝ))

section
variable {a : ℝ} (ha : 0 < a)

include ha in
theorem scale_mem (f : H) :
    MemLp (fun x => Real.sqrt a • f (a * x)) 2 volume := by
  refine MemLp.const_smul (f := fun x => f (a * x)) ?_ (Real.sqrt a)
  exact (memLp_two_iff_integrable_sq_norm
    ((Lp.aestronglyMeasurable f).comp_quasiMeasurePreserving (qmp ha.ne'))).mpr
    (((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).mp (Lp.memLp f)).comp_smul ha.ne')

def scaled (f : H) : H := (scale_mem ha f).toLp _

theorem scaled_apply (f : H) :
    ⇑(scaled ha f) =ᵐ[volume] fun x => Real.sqrt a • f (a * x) :=
  (scale_mem ha f).coeFn_toLp

def stretchLinear : H →ₗ[ℂ] H where
  toFun := scaled ha
  map_add' f g := by
    refine Lp.ext ?_
    filter_upwards [scaled_apply ha (f+g), Lp.coeFn_add (scaled ha f) (scaled ha g),
      scaled_apply ha f, scaled_apply ha g, (qmp ha.ne').ae (Lp.coeFn_add f g)] with x h₁ h₂ h₃ h₄ h₅
    simp only [Pi.add_apply] at *
    rw [h₁, h₂, h₃, h₄, h₅, smul_add]
  map_smul' c f := by
    refine Lp.ext ?_
    filter_upwards [scaled_apply ha (c • f), Lp.coeFn_smul c (scaled ha f),
      scaled_apply ha f, (qmp ha.ne').ae (Lp.coeFn_smul c f)] with x h₁ h₂ h₃ h₄
    simp only [Pi.smul_apply, RingHom.id_apply] at *
    rw [h₁, h₂, h₃, h₄, smul_comm]

/-- Normalized pullback by multiplication by a positive real number. -/
def stretch : H →ₗᵢ[ℂ] H :=
  (stretchLinear ha).isometryOfInner fun f g => by
    change ⟪scaled ha f, scaled ha g⟫_ℂ = ⟪f, g⟫_ℂ
    rw [L2.inner_def, L2.inner_def]
    calc
      _ = ∫ x : ℝ, a • ⟪f (a*x), g (a*x)⟫_ℂ := by
        apply integral_congr_ae
        filter_upwards [scaled_apply ha f, scaled_apply ha g] with x hx hy
        rw [hx, hy, inner_smul_left_eq_smul, inner_smul_right_eq_smul, smul_smul,
          Real.mul_self_sqrt ha.le]
      _ = _ := by
        rw [integral_smul, Measure.integral_comp_mul_left (fun x => ⟪f x, g x⟫_ℂ),
          abs_of_pos (inv_pos.mpr ha), smul_smul, mul_inv_cancel₀ ha.ne', one_smul]

theorem stretch_apply (f : H) :
    ⇑(stretch ha f) =ᵐ[volume] fun x => Real.sqrt a • f (a * x) :=
  scaled_apply ha f

theorem stretch_cancel {b : ℝ} (hb : 0 < b) (hab : b * a = 1) (f : H) :
    stretch ha (stretch hb f) = f := by
  apply Lp.ext
  filter_upwards [stretch_apply ha (stretch hb f), (qmp ha.ne').ae (stretch_apply hb f)]
    with x h₁ h₂
  rw [h₁, h₂, smul_smul, ← Real.sqrt_mul ha.le, mul_comm a b, hab, Real.sqrt_one,
    one_smul, ← mul_assoc, hab, one_mul]

end

/-- The dilation D^j following T^k, with the index order of the manuscript. -/
def atom (j k : ℤ) (f : H) : H :=
  stretch (zpow_pos (show (0:ℝ) < 2 by norm_num) j) (shift k f)

theorem atom_apply (j k : ℤ) (f : H) :
    ⇑(atom j k f) =ᵐ[volume] fun x => Real.sqrt ((2:ℝ)^j) • f (2^j * x - k) := by
  have ha := zpow_pos (show (0:ℝ) < 2 by norm_num) j
  filter_upwards [stretch_apply ha (shift k f), (qmp ha.ne').ae (shift_apply k f)] with x h h'
  unfold atom
  rw [h, h']

end Wavelets
