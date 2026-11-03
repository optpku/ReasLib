/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Nilpotent.GeometricallyReduced
public import ReasLib.FieldTheory.PurelyInseparable.Lift

/-!
# Reducedness transport along purely inseparable lifts

The lift itself is the canonical field-theoretic owner.  This leaf owns only the ring-level
consequence needed when a reduced tensor product is pulled back through such a lift.

@stack 030V
-/

@[expose] public section

open scoped TensorProduct

universe u v w x y

namespace FieldExtension.PurelyInseparable.Lift

end FieldExtension.PurelyInseparable.Lift
