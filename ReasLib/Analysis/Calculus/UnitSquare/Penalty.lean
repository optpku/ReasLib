/-
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Books/ComputationalMethodsInverseProblems_Vogel_2002/README.md (Contributors).
-/

module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import ReasLib.Analysis.Calculus.UnitSquare.Gradient

public section

noncomputable section

namespace VariationalRegularization

/-- The smooth unit-square penalty of `f` is half the iterated integral,
first in `y` and then in `x` over `[0,1]`, of the scalar response `ψ` applied
to the squared magnitude of the within-gradient of `f`. -/
@[expose]
def unitSquareSmoothPenalty (ψ : ℝ → ℝ) : (ℝ × ℝ → ℝ) → ℝ :=
  fun f ↦
    (1 / 2 : ℝ) *
      (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, ψ (unitSquareGradientSq f (x, y)))

/-- The defining integral formula for `unitSquareSmoothPenalty`. -/
theorem unitSquareSmoothPenalty_def (ψ : ℝ → ℝ) (f : ℝ × ℝ → ℝ) :
    unitSquareSmoothPenalty ψ f =
      (1 / 2 : ℝ) *
        (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, ψ (unitSquareGradientSq f (x, y))) := by
  -- This is exactly the exposed definition of the smooth penalty.
  rfl

end VariationalRegularization
