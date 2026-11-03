/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Nilpotent.GeometricallyReduced
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Characteristic-zero geometric reducedness

This leaf owns the ring-level characteristic-zero specialization of
`Algebra.IsGeometricallyReduced`.  The field-extension separability statement
is kept in the field-theory owner
`ReasLib.FieldTheory.Separable.Generated.CharZero`.

@stack 0322
-/

universe u v

namespace Algebra.IsGeometricallyReduced

end Algebra.IsGeometricallyReduced
