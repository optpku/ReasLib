/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.MixedInteger
public import ReasLib.Optimization.Constraints.CuttingPlane
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Mixed-integer cuts and cut application

A mixed cut stores the two coefficient blocks and the right-hand side of a linear
inequality. A valid cut separates a selected point when the inequality is strictly
violated there. The module gives the associated halfspace and characterizes membership
after applying a family of cuts as membership in the original set together with
satisfaction of every cut.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Sections 1.2.2 and 1.2.3.
-/

open scoped Matrix

public section

variable {n p : ℕ}

/-- A cutting plane `α x + γ y ≤ β` for a mixed-integer problem in `n` integer and `p`
continuous variables. -/
structure MixedCut (n p : ℕ) where
  xCoeff : Fin n → ℝ
  yCoeff : Fin p → ℝ
  rhs : ℝ

/-- Construct a mixed cut from its two coefficient functions and right-hand side. -/
def MixedCut.ofCoefficients (xCoeff : Fin n → ℝ) (yCoeff : Fin p → ℝ) (rhs : ℝ) : MixedCut n p :=
  ⟨xCoeff, yCoeff, rhs⟩

namespace MixedCut

/-- The left-hand side `α x + γ y` of a mixed cut evaluated at a mixed point. -/
@[expose] def eval (cut : MixedCut n p) (xy : MixedRealPoint n p) : ℝ :=
  cut.xCoeff ⬝ᵥ xy.1 + cut.yCoeff ⬝ᵥ xy.2

/-- Unfolding equation for `cut.eval xy`. -/
theorem eval_def (cut : MixedCut n p) (xy : MixedRealPoint n p) :
    cut.eval xy = cut.xCoeff ⬝ᵥ xy.1 + cut.yCoeff ⬝ᵥ xy.2 :=
  rfl

/-- The cut inequality is valid on the mixed feasible set `S`. -/
@[expose] def validFor (cut : MixedCut n p) (S : Set (MixedRealPoint n p)) : Prop :=
  is_valid_inequality ((Fin.appendEquiv n p) '' S) (Fin.append cut.xCoeff cut.yCoeff) cut.rhs

/-- `cut.validFor S` unfolds to validity of the flattened inequality on `S`. -/
theorem validFor_iff {cut : MixedCut n p} {S : Set (MixedRealPoint n p)} :
    cut.validFor S ↔
      is_valid_inequality ((Fin.appendEquiv n p) '' S) (Fin.append cut.xCoeff cut.yCoeff) cut.rhs :=
  Iff.rfl

/-- `cut.cutsAt S xy0` means that `cut` is a cutting plane for `S` at `xy0`. -/
@[expose] def cutsAt
    (cut : MixedCut n p)
    (S : Set (MixedRealPoint n p))
    (xy0 : MixedRealPoint n p) : Prop :=
  isCuttingPlaneAt S xy0 cut.xCoeff cut.yCoeff cut.rhs

/-- `cut.cutsAt S xy0` unfolds to validity on `S` together with strict violation at `xy0`. -/
theorem cutsAt_iff
    {cut : MixedCut n p}
    {S : Set (MixedRealPoint n p)}
    {xy0 : MixedRealPoint n p} :
    cut.cutsAt S xy0 ↔ cut.validFor S ∧ cut.rhs < cut.eval xy0 := by
  constructor
  · intro hcut
    exact ⟨hcut.validOnSet, by simpa [MixedCut.eval] using hcut.strictViolation⟩
  · rintro ⟨hvalid, hcutsOff⟩
    exact isCuttingPlaneAt.ofConditions S xy0 cut.xCoeff cut.yCoeff cut.rhs hvalid <|
      by simpa [MixedCut.eval] using hcutsOff

/-- A mixed cut that cuts at `xy0` is valid on `S`. -/
theorem cutsAt_valid
    {cut : MixedCut n p}
    {S : Set (MixedRealPoint n p)}
    {xy0 : MixedRealPoint n p}
    (hcut : cut.cutsAt S xy0) :
    cut.validFor S :=
  hcut.validOnSet

/-- A mixed cut that cuts at `xy0` is strictly violated by `xy0`. -/
theorem cutsAt_cutsOff
    {cut : MixedCut n p}
    {S : Set (MixedRealPoint n p)}
    {xy0 : MixedRealPoint n p}
    (hcut : cut.cutsAt S xy0) :
    cut.rhs < cut.eval xy0 := by
  simpa [MixedCut.eval] using hcut.strictViolation

/-- A mixed cut that cuts at `xy0` excludes `xy0` from the feasible set `S`. -/
theorem cutsAt_not_mem
    {cut : MixedCut n p}
    {S : Set (MixedRealPoint n p)}
    {xy0 : MixedRealPoint n p}
    (hcut : cut.cutsAt S xy0) :
    xy0 ∉ S :=
  isCuttingPlaneAt.not_mem hcut

/-- The halfspace cut out by the inequality `α x + γ y ≤ β`. -/
@[expose] def halfspace (cut : MixedCut n p) : Set (MixedRealPoint n p) :=
  {xy | cut.eval xy ≤ cut.rhs}

/-- Membership in `cut.halfspace` means satisfaction of the cut inequality. -/
theorem mem_halfspace_iff {cut : MixedCut n p} {xy : MixedRealPoint n p} :
    xy ∈ cut.halfspace ↔ cut.eval xy ≤ cut.rhs :=
  Iff.rfl

/-- The mixed point `xy` satisfies the cut inequality `α x + γ y ≤ β`. -/
@[expose] def satisfied (cut : MixedCut n p) (xy : MixedRealPoint n p) : Prop :=
  xy ∈ cut.halfspace

/-- `cut.satisfied xy` unfolds to the scalar inequality `cut.eval xy ≤ cut.rhs`. -/
theorem satisfied_iff {cut : MixedCut n p} {xy : MixedRealPoint n p} :
    cut.satisfied xy ↔ cut.eval xy ≤ cut.rhs :=
  Iff.rfl

/-- Intersecting an LP node with a cut family keeps the parent node and imposes every cut
halfspace in that family. -/
@[expose] def applyCuts
    (node : Set (MixedRealPoint n p))
    (cuts : Set (MixedCut n p)) : Set (MixedRealPoint n p) :=
  {xy | xy ∈ node ∧ ∀ cut ∈ cuts, cut.satisfied xy}

/-- Membership in `applyCuts node cuts` means membership in the parent node together with
satisfaction of every listed cut. -/
theorem mem_applyCuts_iff
    {node : Set (MixedRealPoint n p)}
    {cuts : Set (MixedCut n p)}
    {xy : MixedRealPoint n p} :
    xy ∈ applyCuts node cuts ↔ xy ∈ node ∧ ∀ cut ∈ cuts, cut.satisfied xy :=
  Iff.rfl

end MixedCut
