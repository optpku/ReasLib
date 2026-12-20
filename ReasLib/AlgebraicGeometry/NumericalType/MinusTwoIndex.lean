/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.NumericalType
public import Mathlib.Data.Rat.Defs

/-!
# Minus-two indices

`NumericalType.IsMinusTwoIndex` singles out a component of genus zero
whose self-intersection is minus twice its weight. At a positive weight,
this means its normalized self-intersection is `-2`. The predicate is
defined for indexed genera, weights, and an intersection matrix, and
can be constructed directly from the two equations.
-/

@[expose] public section

namespace NumericalType

/-- The property that an index has component genus zero and diagonal entry equal to
`-2` times its weight. -/
public structure IsMinusTwoIndex {n : ℕ} (componentGenus weight : Fin n → ℕ)
    (intersection : Matrix (Fin n) (Fin n) ℤ) (i : Fin n) : Prop where
  /-- The component at a `(-2)`-index has genus zero. -/
  genus_eq_zero : componentGenus i = 0
  /-- The diagonal entry at a `(-2)`-index is `-2` times its weight. -/
  diag_eq_neg_two_mul_weight : intersection i i = (-2 : ℤ) * weight i

namespace IsMinusTwoIndex

set_option linter.defProp false in
/-- Construct the `(-2)`-index property from its two defining equations. -/
public def ofEquations {n : ℕ} {componentGenus weight : Fin n → ℕ}
    {intersection : Matrix (Fin n) (Fin n) ℤ} {i : Fin n}
    (genus_eq_zero : componentGenus i = 0)
    (diag_eq_neg_two_mul_weight : intersection i i = (-2 : ℤ) * weight i) :
    IsMinusTwoIndex componentGenus weight intersection i :=
  ⟨genus_eq_zero, diag_eq_neg_two_mul_weight⟩

end IsMinusTwoIndex

end NumericalType
