/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-!
# Measurability of real affine maps

For any real coefficients `a` and `d`, the affine map `x ↦ a * x + d`
is measurable for the Borel σ-algebra on the real line. This follows
from measurability of the identity and the arithmetic operations.
-/

public section

namespace MeasureTheory.ProbabilityMeasure

-- Proof sketch: affine maps on `ℝ` are continuous, hence measurable.
/-- Affine self-maps of `ℝ` are measurable. -/
theorem measurable_affineMap (a d : ℝ) : Measurable (fun x : ℝ ↦ a * x + d) := by
  exact (measurable_const (a := a) |>.mul measurable_id).add
    (measurable_const (a := d))

end MeasureTheory.ProbabilityMeasure
