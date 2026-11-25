module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Interval.Finset.Nat
public import ReasLib.Optimization.Algorithms.WeightSequence

@[expose] public section

noncomputable section

/-- The weighted linear optimization oracle-error accumulation for initial error `V0`,
weights `a`, per-step coefficient `Gν`, diameter bound `D`, and exponent `ν`. It adds the
initial contribution `a 0 * V0` to a weighted sum over indices `1` through `t`. -/
def linearOptimizationOracleErrorBound
    (V0 : ℝ) (a : ℕ → ℝ) (Gν D ν : ℝ) (t : ℕ) : ℝ :=
  a 0 * V0 +
    Finset.sum (Finset.Icc 1 t)
        (fun k ↦ Real.rpow (a k) (1 + ν) / Real.rpow (accumulatedWeights a k) ν) *
      Gν * Real.rpow D (1 + ν)

/-- The weighted oracle-error accumulation expands to the initial contribution plus the
sum of real-power ratios of each weight and its accumulated weight, scaled by
`Gν * Real.rpow D (1 + ν)`. -/
theorem linearOptimizationOracleErrorBound_def
    (V0 : ℝ) (a : ℕ → ℝ) (Gν D ν : ℝ) (t : ℕ) :
    linearOptimizationOracleErrorBound V0 a Gν D ν t =
      a 0 * V0 +
        Finset.sum (Finset.Icc 1 t)
            (fun k ↦ Real.rpow (a k) (1 + ν) / Real.rpow (accumulatedWeights a k) ν) *
          Gν * Real.rpow D (1 + ν) :=
  rfl

/-- The weighted linear-oracle error bound for a strongly convex composite method adds
the initial gap contribution `a 0 * V0` to the sum over `1 ≤ k ≤ t` of
`a k` to the power `1 + 2 * v` divided by the accumulated weight to the power
`2 * v`. The sum is scaled by `Gv ^ 2 * Real.rpow D (2 * v) / (2 * sigmaPsi)`. -/
def stronglyConvexLinearOracleErrorBound
    (V0 : ℝ) (a : ℕ → ℝ) (v Gv D sigmaPsi : ℝ) (t : ℕ) : ℝ :=
  a 0 * V0 +
    Finset.sum (Finset.Icc 1 t)
        (fun k ↦ Real.rpow (a k) (1 + 2 * v) / Real.rpow (accumulatedWeights a k) (2 * v)) *
      (Gv ^ (2 : ℕ) * Real.rpow D (2 * v) / (2 * sigmaPsi))

/-- The strongly convex linear-oracle error bound expands to the initial gap contribution
plus the scaled sum of the real-power ratios of weights to accumulated weights over
indices `1` through `t`. -/
theorem stronglyConvexLinearOracleErrorBound_def
    (V0 : ℝ) (a : ℕ → ℝ) (v Gv D sigmaPsi : ℝ) (t : ℕ) :
    stronglyConvexLinearOracleErrorBound V0 a v Gv D sigmaPsi t =
      a 0 * V0 +
        Finset.sum (Finset.Icc 1 t)
            (fun k ↦ Real.rpow (a k) (1 + 2 * v) / Real.rpow (accumulatedWeights a k) (2 * v)) *
          (Gv ^ (2 : ℕ) * Real.rpow D (2 * v) / (2 * sigmaPsi)) := rfl

end
