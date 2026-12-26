module

public import Mathlib.Analysis.Fourier.LpSpace
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Topology.Connected.PathConnected

/-! # The two questions in the introduction
We specify an actual Hilbert basis by its almost-everywhere formula. The summation
uses extended nonnegative reals so that a divergent sum cannot default to zero. -/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped ENNReal FourierTransform

namespace Wavelets

abbrev H := Lp ℂ 2 (volume : Measure ℝ)

/-- Complex dyadic orthonormal wavelets, with integer powers of the dilation
and integer shifts. The shift acts first. -/
def W : Set H := {ψ | ∃ b : HilbertBasis (ℤ × ℤ) ℂ H, ∀ j k : ℤ,
  ∀ᵐ x ∂volume, b (j,k) x = Real.sqrt ((2 : ℝ) ^ j) • ψ (2 ^ j * x - (k : ℝ))}

/-- The Fourier transform uses the character with exponent −2πi x ξ. -/
def dimension (ψ : H) (ξ : ℝ) : ℝ≥0∞ :=
  ∑' j : ℕ, ∑' k : ℤ, ENNReal.ofReal (‖(𝓕 ψ : H) ((2 : ℝ) ^ (j+1) * (ξ + k))‖ ^ 2)

def Wd (d : ℝ → ℝ≥0∞) : Set H := {ψ | ψ ∈ W ∧ dimension ψ =ᵐ[volume] d}

/-- Theorem 1 of the manuscript. -/
def Connectivity : Prop := IsPathConnected W

/-- Theorem 2 of the manuscript, with occurrence expressed by nonemptiness. -/
def FixedDimensionConnectivity : Prop :=
  ∀ d : ℝ → ℝ≥0∞, (Wd d).Nonempty → IsPathConnected (Wd d)

end Wavelets
