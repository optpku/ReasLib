/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Source: https://github.com/YuanheZ/lean-stat-learning-theory
-/

/-
Copyright (c) 2026 Yuanhe Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuanhe Zhang, Jason D. Lee, Fanghui Liu

Adapted from SLT/CoveringNumber.lean at
 d0f506f0a695018265dccb33bcb05e2f5ca1c876 (Apache-2.0).
The dimension-independent argument now uses the Haar measure of open balls.
-/
module

public import ReasLib.MeasureTheory.Measure.Haar.Packing
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

@[expose] public section

/-!
# Euclidean volume counting for strictly separated finite sets

The packing estimate specializes the normed-space theorem to coordinate
space. The ratio of volumes cancels the unit ball volume, also in dimension zero.

The argument is the standard volumetric packing proof; see Vershynin,
*High-Dimensional Probability*, Section 4.2, and the source above.
-/

noncomputable section

open Set Metric MeasureTheory Finset
open scoped NNReal ENNReal

namespace EuclideanSpace

/-- Volumetric packing bound including dimension zero. The finite set may be any
strictly separated subset of the closed ball; it need not fill that ball. -/
theorem finset_card_le_of_isSeparated {ι : Type*} [Fintype ι]
    {t : Finset (EuclideanSpace ℝ ι)} {R : ℝ} {ε : ℝ≥0}
    (hR : 0 ≤ R) (hε : 0 < ε)
    (hsub : (t : Set (EuclideanSpace ℝ ι)) ⊆ Metric.closedBall 0 R)
    (hsep : Metric.IsSeparated (ε : ℝ≥0∞) (t : Set (EuclideanSpace ℝ ι))) :
    (t.card : ℝ) ≤ (1 + 2 * R / (ε : ℝ)) ^ Fintype.card ι := by
  simpa using Metric.finset_card_le_of_isSeparated_closedBall hR hε hsub hsep

end EuclideanSpace

end
