/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Lattice.Bounded
public import Mathlib.Data.Set.Lattice.Disjoint
public import Mathlib.Data.Set.Lattice.Image
public import Mathlib.Data.Set.Lattice.Indexed
public import Mathlib.Data.Set.Lattice.Order
public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Finset.Union
public import Mathlib.Topology.ContinuousOn
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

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

namespace PiecewiseLinearOnInterval

/-- The interval breakpoints of a piecewise-linear witness are the piece endpoints that lie in the
ambient interval. -/
noncomputable def breakpoints {l u : ℝ} {π : ℝ → ℝ}
    (hπ : PiecewiseLinearOnInterval l u π) : Finset ℝ :=
  ((Finset.univ.image hπ.lower) ∪ Finset.univ.image hπ.upper).filter
    (fun x ↦ x ∈ Set.Icc l u)

/-- The affine pieces of a piecewise-linear witness use at most two distinct slopes. -/
def HasAtMostTwoSlopes {l u : ℝ} {π : ℝ → ℝ}
    (hπ : PiecewiseLinearOnInterval l u π) : Prop :=
  ∃ slope₁ slope₂ : ℝ, ∀ i, hπ.slope i = slope₁ ∨ hπ.slope i = slope₂

/-- The slope restriction is equivalent to the existence of two real values, possibly equal,
such that each piece has one of those slopes. -/
theorem hasAtMostTwoSlopes_iff {l u : ℝ} {π : ℝ → ℝ}
    {hπ : PiecewiseLinearOnInterval l u π} :
    hπ.HasAtMostTwoSlopes ↔
      ∃ slope₁ slope₂ : ℝ, ∀ i, hπ.slope i = slope₁ ∨ hπ.slope i = slope₂ :=
  Iff.rfl

end PiecewiseLinearOnInterval

/-- The restriction of `π` to `[0, 1]` is continuous and piecewise linear with at most two
slopes, as witnessed by a finite cover by affine pieces. -/
def ContinuousTwoSlopePiecewiseLinearOnUnitInterval (π : ℝ → ℝ) : Prop :=
  ContinuousOn π (Set.Icc (0 : ℝ) 1) ∧
    ∃ hpiece : PiecewiseLinearOnInterval 0 1 π, hpiece.HasAtMostTwoSlopes

/-- Unfolding the two-slope piecewise-linear hypothesis on `[0, 1]` recovers continuity together
with an interval piecewise-linear witness having at most two slopes. -/
theorem continuousTwoSlopePiecewiseLinearOnUnitInterval_iff {π : ℝ → ℝ} :
    ContinuousTwoSlopePiecewiseLinearOnUnitInterval π ↔
      ContinuousOn π (Set.Icc (0 : ℝ) 1) ∧
        ∃ hpiece : PiecewiseLinearOnInterval 0 1 π, hpiece.HasAtMostTwoSlopes :=
  Iff.rfl

/-- A continuous two-slope piecewise-linear function on `[0, 1]` is continuous on `[0, 1]`. -/
theorem ContinuousTwoSlopePiecewiseLinearOnUnitInterval.continuous
    {π : ℝ → ℝ} (hπ : ContinuousTwoSlopePiecewiseLinearOnUnitInterval π) :
    ContinuousOn π (Set.Icc (0 : ℝ) 1) :=
  hπ.1

/-- A continuous two-slope piecewise-linear function on `[0, 1]` admits a piecewise-linear
witness with at most two slopes. -/
theorem ContinuousTwoSlopePiecewiseLinearOnUnitInterval.exists_piecewiseLinearOnInterval
    {π : ℝ → ℝ} (hπ : ContinuousTwoSlopePiecewiseLinearOnUnitInterval π) :
    ∃ hpiece : PiecewiseLinearOnInterval 0 1 π, hpiece.HasAtMostTwoSlopes :=
  hπ.2
