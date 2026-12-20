/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Order.Monoid.Unbundled.WithTop
public import Mathlib.Analysis.Normed.Lp.PiLp

/-!
# Block objectives on finite products

On a finite dependent ℓ² product, `PiLp.blockObjective` adds the sum of the
coordinate costs to a real-valued coupling that can depend on every coordinate.
The objective takes values in `WithTop ℝ`, so a coordinate cost can be infinite.
-/

public section

open scoped BigOperators

namespace PiLp

universe u v

/-- The objective on a finite dependent ℓ² product sums the coordinate costs in
`WithTop ℝ` and adds the real-valued coupling coerced to `WithTop ℝ`. -/
@[expose] noncomputable def blockObjective {ι : Type u} [Fintype ι] {E : ι → Type v}
    (cost : (i : ι) → E i → WithTop ℝ) (coupling : PiLp 2 E → ℝ) : PiLp 2 E → WithTop ℝ :=
  fun point ↦ (∑ i, cost i (point i)) + (coupling point : WithTop ℝ)

/-- Evaluating the block objective at a point gives the sum of the costs at its
coordinates plus the coerced value of the real-valued coupling at that point. -/
theorem blockObjective_apply {ι : Type u} [Fintype ι] {E : ι → Type v}
    (cost : (i : ι) → E i → WithTop ℝ) (coupling : PiLp 2 E → ℝ) (point : PiLp 2 E) :
    blockObjective cost coupling point =
      (∑ i, cost i (point i)) + (coupling point : WithTop ℝ) := by
  -- Evaluating the objective at `point` gives exactly the defining sum.
  rfl

end PiLp
