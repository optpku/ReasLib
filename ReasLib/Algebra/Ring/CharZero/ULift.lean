/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.CharZero.Defs
public import Mathlib.Algebra.Ring.ULift

/-!
# Characteristic zero under universe lifting

An additive monoid with one of characteristic zero retains characteristic zero after
applying `ULift`. Projecting an equality of natural number casts with `ULift.down`
reduces injectivity of the lifted cast to injectivity of the original cast.
-/

@[expose] public section

universe u v

namespace ULift

/-- A universe lift of an additive monoid with one of characteristic zero has
characteristic zero. -/
instance instCharZero {R : Type u} [AddMonoidWithOne R] [CharZero R] :
    CharZero (ULift.{v} R) where
  cast_injective := fun _ _ equality ↦ Nat.cast_injective (congrArg ULift.down equality)

end ULift
