/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
-/

module

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Basic.Real.Basic

/-!
# Integral sets of real vectors

A set of real-valued functions is integral if it equals the convex hull of its
integer-valued points. Integral sets are convex and include singletons at integer
points. In finite dimensions their extreme points are integral. Coordinate
relabeling and translation by an integer vector preserve integrality.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Section 4.1.
-/

public section

namespace ReasLib.Optimization.IntegerProgramming

/-- A subset of `ι → ℝ` is integral when it equals the convex hull of its integer-valued points. -/
def is_integral {ι : Type*} (P : Set (ι → ℝ)) : Prop :=
  P =
    convexHull ℝ
      (P ∩ Set.range (fun z : ι → ℤ ↦ Int.cast ∘ z))

/-- A set of real-valued functions is integral exactly when it equals the convex hull of its integer-valued points. -/
theorem is_integral_iff {ι : Type*} {P : Set (ι → ℝ)} :
    is_integral P ↔
      P =
        convexHull ℝ
          (P ∩ Set.range (fun z : ι → ℤ ↦ Int.cast ∘ z)) :=
  Iff.rfl

/-- Every integral set of real-valued functions is convex. -/
theorem is_integral.convex {ι : Type*} {P : Set (ι → ℝ)} (hP : is_integral P) :
    Convex ℝ P := by
  rw [hP]
  exact convex_convexHull ℝ _

end ReasLib.Optimization.IntegerProgramming
