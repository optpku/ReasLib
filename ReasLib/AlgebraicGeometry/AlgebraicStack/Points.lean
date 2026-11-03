/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.FieldValuedPoint

/-!
# Points of an algebraic stack

A point of an algebraic stack `X` over a scheme `S` is an equivalence class of morphisms
`Spec(K) ⟶ X` from spectra of fields. Two such morphisms are equivalent when they become
2-isomorphic after restriction along a common field extension.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicStack

namespace Points

variable {S : Scheme.{u}} {X : GroupoidsOver S} 

end Points

end AlgebraicGeometry.AlgebraicStack
