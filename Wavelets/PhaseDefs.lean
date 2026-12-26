module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # The prescribed frequency modulus -/

@[expose] public section

open MeasureTheory

namespace Wavelets

/-- The modulus of the frequency-side function `f` equals the indicator of `E` almost
everywhere. This definition makes no assumptions about either tiling. -/
def HasModulus (f : Lp ℂ 2 (volume : Measure ℝ)) (E : Set ℝ) : Prop :=
  ∀ᵐ x ∂volume, ‖f x‖ = E.indicator (fun _ => (1 : ℝ)) x

end Wavelets
