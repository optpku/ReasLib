/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Order.Int.ConditionallyCompleteOrder
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Mathlib.Order.WithBotTop
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Dimension
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.FiberDimension
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Presentation
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Noetherian
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Points.Induced

/-!
# Dimension of a locally Noetherian algebraic stack

The dimension of a locally Noetherian algebraic stack is the supremum of its
dimensions at points. Local dimensions are differences `dim_u(U) - dim_{e(u)}(R_u)`
along presentations, valued in `EInt` so that they may be negative.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicStack

/-- Convert a `WithBot ℕ∞` dimension to an extended integer. -/
def dimensionToEInt (d : WithBot ℕ∞) : EInt :=
  WithBot.map (WithTop.map Int.ofNat) d

/-- `dimensionToEInt` is `WithBot.map` of `WithTop.map Int.ofNat`. -/
theorem dimensionToEInt_apply (d : WithBot ℕ∞) :
    dimensionToEInt d = WithBot.map (WithTop.map Int.ofNat) d :=
  rfl

/-- The difference of two `WithBot ℕ∞` dimensions, as an extended integer. -/
def dimensionDiff (a b : WithBot ℕ∞) : EInt :=
  match a, b with
  | none, _ => ⊥
  | some _, none => ⊤
  | some none, some none => ⊤
  | some none, some (some _) => ⊤
  | some (some _), some none => ⊥
  | some (some n), some (some m) => ((n : ℤ) - (m : ℤ) : EInt)

/-- On finite values, `dimensionDiff` is ordinary integer subtraction. -/
theorem dimensionDiff_nat (n m : ℕ) :
    dimensionDiff n m = ((n : ℤ) - (m : ℤ) : EInt) :=
  rfl

namespace Presentation

end Presentation

end AlgebraicGeometry.AlgebraicStack
