/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

/-
Copyright (c) 2026 Yuan Liao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuan Liao
Source: https://github.com/qinz1yang/differential-geometry
-/

/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Prod
public import Mathlib.Order.Interval.Set.Basic

/-!
# The symmetric unit square

The product of the intervals from `-1` to `1` is the domain of the planar
uniform distribution and the base of the cylinder used in PL splicing.
-/

@[expose] public section

namespace Set

/-- The square `[-1,1] × [-1,1]` in Cartesian coordinates. -/
def symmetricUnitSquare : Set (ℝ × ℝ) :=
  Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1

/-- The four coordinate bounds for the symmetric unit square. -/
theorem mem_symmetricUnitSquare {p : ℝ × ℝ} :
    p ∈ symmetricUnitSquare ↔ (-1 ≤ p.1 ∧ p.1 ≤ 1) ∧ (-1 ≤ p.2 ∧ p.2 ≤ 1) :=
  Iff.rfl

end Set
