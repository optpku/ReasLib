/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Homology.ComplexShapeSigns
import Mathlib.Tactic.CrossRefAttribute

/-!
# Tensor signs for integer chain degrees

The downward complex shape on `ℤ` carries the usual Koszul sign character.  This is a property
of the indexing shape itself, so it lives below all chain-DGA and monoid constructions.
-/

@[expose] public section

namespace ComplexShape.downInt

/-- The sign character on integer chain degrees. -/
def signCharacter : Multiplicative ℤ →* ℤˣ :=
  MonoidHom.mk' Int.negOnePow Int.negOnePow_add

end ComplexShape.downInt
