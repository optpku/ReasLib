/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.CommSq
public import Mathlib.Basic.IsEmpty.Basic

/-!
# Lifts in commutative squares

This module re-exports Mathlib's API for diagonal lifts in commutative squares.
`CommSq.LiftStruct` records a diagonal morphism and its two factorization equations,
while `CommSq.HasLift` expresses existence of such a diagonal. The module also
re-exports basic lemmas relating emptiness and nonemptiness of types.
-/

@[expose] public section

namespace CategoryTheory.CommSq

variable {C : Type*} [Category* C]
variable {W X Y Z : C} {f : W ⟶ X} {i : W ⟶ Y} {p : X ⟶ Z} {g : Y ⟶ Z}

end CategoryTheory.CommSq
