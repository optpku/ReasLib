/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.InnerProductSpace.Dual
public import ReasLib.FunctionalAnalysis.SequenceSpace.L1.Transpose
public import ReasLib.MeasureTheory.UnitL2.IntervalCoordinateOperator

/-!
# Adjoint of the interval-coordinate operator

The real Riesz identification of `UnitL2` with its strong dual turns the
transpose of the interval-coordinate operator into a map from `UnitL2` to
the strong dual of ℓ¹. Evaluating the resulting functional on a sequence
gives the inner product with its synthesized vector. On a coordinate unit
vector, this reduces to the inner product with the corresponding rational
interval indicator.
-/

public section

noncomputable section

open scoped InnerProductSpace

namespace L1Seq

/-- The transpose of the interval-coordinate operator, reindexed through the real Riesz
identification of `UnitL2` with its strong dual. -/
noncomputable def intervalCoordinateAdjoint : UnitL2 →L[ℝ] StrongDual ℝ L1Seq :=
  intervalCoordinateOperator.paperTranspose.comp
    (InnerProductSpace.toDual ℝ UnitL2).toContinuousLinearEquiv.toContinuousLinearMap

/-- Evaluation of the interval-coordinate adjoint at an ℓ¹ vector is the inner product
with the corresponding synthesized interval vector. -/
theorem intervalCoordinateAdjoint_apply (y : UnitL2) (a : L1Seq) :
    intervalCoordinateAdjoint y a = ⟪y, intervalCoordinateOperator a⟫_ℝ := by
  simp [intervalCoordinateAdjoint, ContinuousLinearMap.paperTranspose_apply]

/-- Evaluating the interval-coordinate adjoint at the `n`th ℓ¹ unit vector gives the
inner product with the `n`th rational interval-indicator vector. -/
theorem intervalCoordinateAdjoint_apply_single (y : UnitL2) (n : ℕ) :
    intervalCoordinateAdjoint y (lp.single 1 n (1 : ℝ)) =
      ⟪y, UnitL2.rationalIntervalVec n⟫_ℝ := by
  rw [intervalCoordinateAdjoint_apply, intervalCoordinateOperator_apply_single]

end L1Seq
