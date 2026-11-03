/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Jacobson.Ideal
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Jacobson ideals and quotient units

The canonical statements use `Ideal.jacobson ⊥`, matching Mathlib's ideal-level API. Thin
bridges to `Ring.jacobson` retain the source formulation and the interface used by existing
downstream files.

@stack 0AME
-/

@[expose] public section

universe u

namespace Ideal

variable {R : Type u} [CommRing R]

end Ideal

variable {R : Type u} [CommRing R]

