/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Group.Action.Hom
public import Mathlib.Algebra.Group.Basic
public import Mathlib.Data.Int.Cast.Lemmas
public import Mathlib.GroupTheory.GroupAction.Hom
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Natural numbers acting on integers

Natural numbers act on integers by translation through the additive homomorphism `ℕ →+ ℤ`.
This action is independent of graded rings and modules, so it lives at the group-action layer.
-/

@[expose] public section

namespace AddAction

/-
API design: the `AddAction` is the sole global data owner; its inherited `VAdd` supplies `+ᵥ`.
Defining the action by `compHom` exposes the canonical additive map and avoids a second standalone
`VAdd` instance whose definitional equality could depend on import order.
-/

/-- Natural numbers act on integers by addition through the canonical cast `ℕ → ℤ`. -/
@[stacks 01CV "natural numbers acting on integers"]
instance natInt : AddAction ℕ ℤ :=
  AddAction.compHom ℤ Int.ofNatHom.toAddMonoidHom

end AddAction

