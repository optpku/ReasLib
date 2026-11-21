/-
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Books/ComputationalMethodsInverseProblems_Vogel_2002/README.md (Contributors).
-/

module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

public section

noncomputable section

namespace VariationalRegularization

/-- The `L²` pairing on the unit square `[0,1] × [0,1]`, defined by the iterated
integral of the pointwise product of two real-valued functions. -/
@[expose]
def unitSquareL2Pairing (u h : ℝ × ℝ → ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, u (x, y) * h (x, y)

/-- The unit-square `L²` pairing integrates the pointwise product over
`[0,1]` first in `y` and then in `x`. -/
theorem unitSquareL2Pairing_def (u h : ℝ × ℝ → ℝ) :
    unitSquareL2Pairing u h =
      ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, u (x, y) * h (x, y) := by
  rfl

end VariationalRegularization
