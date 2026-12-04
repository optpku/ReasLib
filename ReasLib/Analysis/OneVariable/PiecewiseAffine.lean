/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Lattice.Bounded
public import Mathlib.Data.Set.Lattice.Disjoint
public import Mathlib.Data.Set.Lattice.Image
public import Mathlib.Data.Set.Lattice.Indexed
public import Mathlib.Data.Set.Lattice.Order
public import Mathlib.Order.Interval.Set.Basic

/-!
# Piecewise affine functions on real intervals

`PiecewiseLinearOnInterval` records a finite closed-interval cover and a slope and
intercept for each piece. Its breakpoints are the piece endpoints within the ambient
interval. The module also packages continuity on `[0, 1]` together with a piecewise
affine description using at most two slopes.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*,
  Sections 2.14 and 6.3.1.
-/

@[expose] public section

/-- A finite cover of `Set.Icc l u` by closed intervals on each of which `f` agrees with a specified
affine function. -/
structure PiecewiseLinearOnInterval (l u : ℝ) (f : ℝ → ℝ) where
  pieces : ℕ
  lower : Fin pieces → ℝ
  upper : Fin pieces → ℝ
  slope : Fin pieces → ℝ
  intercept : Fin pieces → ℝ
  lower_le_upper : ∀ j, lower j ≤ upper j
  cover : Set.Icc l u ⊆ ⋃ j, Set.Icc (lower j) (upper j)
  eq_affine : ∀ j x, x ∈ Set.Icc (lower j) (upper j) → f x = slope j * x + intercept j

namespace PiecewiseLinearOnInterval

variable {l u : ℝ} {f : ℝ → ℝ}

/-- The closed interval between the lower and upper bounds of piece `j`. -/
def pieceInterval (h : PiecewiseLinearOnInterval l u f) (j : Fin h.pieces) : Set ℝ :=
  Set.Icc (h.lower j) (h.upper j)

/-- Every point of the covered interval lies in at least one piece interval. -/
theorem exists_mem_pieceInterval (h : PiecewiseLinearOnInterval l u f) {x : ℝ}
    (hx : x ∈ Set.Icc l u) : ∃ j, x ∈ h.pieceInterval j :=
  Set.mem_iUnion.mp (h.cover hx)

end PiecewiseLinearOnInterval
