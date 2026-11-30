module

public import Mathlib.Basic.Real.Basic

public section

/-- A rational number `exact` is compatible with a three-decimal display `displayed` when
the absolute difference between them is strictly less than one half-thousandth. -/
@[expose] def Rat.roundsToThreeDecimals (exact displayed : ℚ) : Prop :=
  |(exact : ℝ) - displayed| < (1 : ℝ) / 2000
