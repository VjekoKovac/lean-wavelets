module

public import Wavelets.Covariance

/-! # The Fourier-side core and detail spaces -/

@[expose] public section
noncomputable section
namespace Wavelets

open MeasureTheory Submodule Filter Set
open scoped FourierTransform InnerProductSpace ENNReal

/-- D^j in frequency coordinates. -/
def D (j : ℤ) : H →ₗᵢ[ℂ] H := stretch (show (0:ℝ) < 2 ^ (-j) by positivity)

theorem D_apply (j : ℤ) (f : H) :
    ⇑(D j f) =ᵐ[volume] fun x => Real.sqrt ((2:ℝ)^(-j)) • f ((2:ℝ)^(-j)*x) :=
  stretch_apply _ _

/-- The basis in Fourier variables. -/
def system (f : H) (i : ℤ × ℤ) : H := D i.1 (modulate i.2 f)

def negative (j : ℕ) : ℤ := -((j : ℤ) + 1)

def low (f : H) (j : ℕ) (k : ℤ) : H := D (negative j) (modulate k f)

theorem low_apply (f : H) (j : ℕ) (k : ℤ) :
    ⇑(low f j k) =ᵐ[volume] fun x =>
      Real.sqrt ((2:ℝ)^(j+1)) • modulate k f ((2:ℝ)^(j+1)*x) := by
  simpa only [low, negative, neg_neg, ← Int.natCast_succ, zpow_natCast] using
    D_apply (negative j) (modulate k f)

def lowEnergy (f g : H) : ℝ≥0∞ :=
  ∑' j : ℕ, ∑' k : ℤ, ‖⟪low f j k, g⟫_ℂ‖ₑ ^ 2

def spectralSum (f : H) (x : ℝ) : ℝ≥0∞ :=
  ∑' j : ℕ, ‖f ((2 : ℝ)^(j+1)*x)‖ₑ ^ 2

/-- Characterization by an indexed Hilbert basis after conjugation by Plancherel. -/
def BasisFor (f : H) : Prop := ∃ b : HilbertBasis (ℤ × ℤ) ℂ H, ⇑b = system f

/-- The closed subspace of frequencies below a specified scale. -/
def below (f : H) (n : ℤ) : Submodule ℂ H :=
  (span ℂ (system f '' {i | i.1 < n})).topologicalClosure

abbrev core (f : H) := below f 0

def SI (K : Submodule ℂ H) : Prop :=
  ∀ k : ℤ, ∀ g ∈ K, modulate k g ∈ K

end Wavelets
