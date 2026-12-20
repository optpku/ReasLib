/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Order.SuccPred.PNat
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.CategoryTheory.InverseSystem.Preorder

/-!
# Positive Inverse Systems

This leaf specializes the order-dual inverse-system vocabulary to positive natural numbers.  The
index category is `OrderDual ℕ+`, so a comparison `i ≤ j` supplies a morphism from the stage at
`j` to the stage at `i`.

The generic transition-map API belongs to `OrderDualInverseSystem`; this leaf only adds the
positive-natural successor map and its factorization law.  It is independent of limits, sections,
surjectivity, and additive structure.
-/

@[expose] public section

universe v u

namespace CategoryTheory

/-- A positive sequential inverse system in `C`, indexed by `OrderDual ℕ+`. -/
abbrev PNatInverseSystem (C : Type u) [Category.{v} C] :=
  OrderDualInverseSystem ℕ+ C

namespace PNatInverseSystem

variable {C : Type u} [Category.{v} C]

/-- The object at positive stage `n` of a positive inverse system. -/
abbrev stage (F : PNatInverseSystem C) (n : ℕ+) : C :=
  F.obj (OrderDual.toDual n)

/-- The immediate transition morphism from positive stage `n + 1` to stage `n`. -/
abbrev stepMap (F : PNatInverseSystem C) (n : ℕ+) :
    F.stage (n + 1) ⟶ F.stage n :=
  OrderDualInverseSystem.transitionMap F (PNat.lt_succ_self n).le

/-- The transition from ordinary degree `d + n` back to degree `n`, after converting both
degrees to positive tower indices. -/
@[stacks 0GYM "degree-shifting transition in a positive inverse system"]
abbrev degreeTransition (F : PNatInverseSystem C) (d n : ℕ) :
    F.stage (Nat.succPNat (d + n)) ⟶ F.stage (Nat.succPNat n) :=
  OrderDualInverseSystem.transitionMap F
    (Nat.succPNat_mono (Nat.le_add_left n d))

end PNatInverseSystem

end CategoryTheory
