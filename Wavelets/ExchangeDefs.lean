module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
The two tilings and the dimension formula of §5 of *Wavelets Connectivity Problem*.
All sums take values in the extended nonnegative reals. The predicates require
tiling almost everywhere and place no conditions on the exceptional orbits.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace Wavelets.Exchange

/-- Indicator with values in the extended nonnegative reals. -/
def ind (E : Set ℝ) : ℝ → ℝ≥0∞ := E.indicator (fun _ => 1)

/-- Integer periodization, counting all translates with multiplicities. -/
def per (f : ℝ → ℝ≥0∞) (x : ℝ) : ℝ≥0∞ := ∑' k : ℤ, f (x + (k : ℝ))

/-- Dyadic orbit sum, using all integer powers of two. -/
def dyadic (f : ℝ → ℝ≥0∞) (x : ℝ) : ℝ≥0∞ := ∑' j : ℤ, f ((2 : ℝ) ^ j * x)

/-- Measurable simultaneous translation and dilation tile. -/
structure IsWaveletSet (E : Set ℝ) : Prop where
  measurable : MeasurableSet E
  translates : ∀ᵐ x ∂volume, per (ind E) x = 1
  dilates : ∀ᵐ x ∂volume, dyadic (ind E) x = 1

/-- The paper's dimension formula evaluated on the squared Fourier modulus. -/
def dimSum (f : ℝ → ℝ≥0∞) (x : ℝ) : ℝ≥0∞ :=
  ∑' j : ℕ, ∑' k : ℤ, f ((2 : ℝ) ^ (j + 1) * (x + (k : ℝ)))

/-- MSF dimension. The first exponent is one, with no term at exponent zero. -/
def dimension (E : Set ℝ) : ℝ → ℝ≥0∞ := dimSum (ind E)

/-- Multiplication of a set by the positive dyadic factor 2^L. -/
def scale (L : ℕ) (E : Set ℝ) : Set ℝ := (fun x => (2 : ℝ) ^ L * x) '' E

/-- The exchange of §5, equation labelled wavelet-set-exchange. -/
def exchange (E T A : Set ℝ) (L : ℕ) : Set ℝ :=
  (E \ (T ∪ scale L A)) ∪ (A ∪ scale L T)

/-- A piecewise integer translation witnessing a bijection. The proofs of
tiling and dimension preservation need no measurability of the witness. -/
def Matched (T A : Set ℝ) : Prop :=
  ∃ τ : ℝ → ℝ, BijOn τ T A ∧ ∀ t ∈ T, ∃ k : ℤ, τ t = t + (k : ℝ)

end Wavelets.Exchange
