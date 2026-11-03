/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.Basic
public import ReasLib.CategoryTheory.Fibered.Representable.Slice.Map

/-!
# Field-valued points of an algebraic stack

A field-valued point of a category fibred in groupoids `X` over a scheme `S` is a
morphism `Spec(K) ⟶ X` from the spectrum of a field. Two such morphisms are related
when they fit in a 2-commutative square after restriction along a common field
extension.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicStack

namespace FieldValuedPoint

variable {S : Scheme.{u}} {X : GroupoidsOver S}

namespace Factorization

end Factorization

namespace CommonExtension

end CommonExtension

end FieldValuedPoint

end AlgebraicGeometry.AlgebraicStack
