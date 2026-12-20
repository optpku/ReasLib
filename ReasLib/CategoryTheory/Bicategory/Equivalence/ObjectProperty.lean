/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

import Mathlib.Tactic.CrossRefAttribute
public import Mathlib.CategoryTheory.ObjectProperty.Basic
public import ReasLib.CategoryTheory.Bicategory.Equivalence.Calculus.Composition

/-!
# Equivalence closure of bicategorical object properties

This module gives the bicategorical analogue of `ObjectProperty.isoClosure`:
closure under equivalence, its universal property, and the corresponding
transport typeclass.
-/

@[expose] public section

universe w v u

namespace CategoryTheory

open Bicategory
open scoped Bicategory

namespace ObjectProperty

variable {D : Type u} [Bicategory.{w, v} D]

/-- An object property on a bicategory is closed under equivalences when equivalent objects
satisfy it simultaneously. For the associated full subbicategory this is precisely repleteness. -/
@[stacks 0040 "object property closed under bicategorical equivalences"]
class IsClosedUnderEquivalences (P : ObjectProperty D) : Prop where
  /-- Transport the object property across a bicategorical equivalence. -/
  of_equivalence {X Y : D} (e : X ≌ Y) (hX : P X) : P Y

/- Proof strategy: apply `IsClosedUnderEquivalences.of_equivalence` directly. -/

/- Proof strategy: use `prop_of_equivalence P e` in the forward direction and
`prop_of_equivalence P e.symm` in the reverse direction. -/

/-- The closure under bicategorical equivalences of an object property, analogous to mathlib
`ObjectProperty.isoClosure`. -/
@[stacks 0040 "closure of an object property under bicategorical equivalences"]
def equivalenceClosure (P : ObjectProperty D) : ObjectProperty D :=
  fun X ↦ ∃ (Y : D) (_ : P Y), Nonempty (X ≌ Y)

/- Proof strategy: unfold `equivalenceClosure`; both sides are definitionally identical. -/

/- Proof strategy: use the object itself and `Bicategory.Equivalence.id`. -/

/- Proof strategy: use `X`, `hX`, and the reversed equivalence `e.symm`. -/

/- Proof strategy: retain the witnessing object and equivalence, and transport its property
along `h`. -/

/- Proof strategy: if `X ≌ Z` witnesses membership of `X` and `e : X ≌ Y`, use
`e.symm.trans` followed by the original equivalence to witness membership of `Y`. -/

/- Proof strategy: use `le_antisymm`; transport the witness property back across its equivalence,
and use `le_equivalenceClosure` for the reverse inclusion. -/

/- Proof strategy: one direction factors through `P.le_equivalenceClosure`; for the other, apply
monotonicity and `Q.equivalenceClosure_eq_self`. -/

/- Proof strategy: use `equivalenceClosure_eq_self` forward; conversely rewrite by the equality
and use the canonical closure instance. -/

end ObjectProperty

end CategoryTheory
