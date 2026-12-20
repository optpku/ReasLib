/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.Bicategory.Functor.Pseudofunctor
public import ReasLib.CategoryTheory.Bicategory.CostructuredArrow.Basic
public import ReasLib.CategoryTheory.Bicategory.LocallyInduced.Construction

/-!
# Basic strict costructured arrows

The generic owner for strict costructured-arrow objects, maps, and cells.  Its
computational API for identities, composites, and whiskering is in
`StrictCostructuredArrow.Computations`; `StrictSlice` is the specialization to
the identity strict pseudofunctor.
-/

@[expose] public section

universe wA vA uA wC vC uC

namespace CategoryTheory

open Bicategory
open scoped Bicategory

namespace Bicategory

variable {A : Type uA} [Bicategory.{wA, vA} A]
variable {C : Type uC} [Bicategory.{wC, vC} C]

/-- An object of the strict costructured-arrow bicategory of `K` over `X`: an object `left : A`
together with a structural `1`-morphism `K.obj left ⟶ X`. -/
@[ext]
structure StrictCostructuredArrow (K : StrictPseudofunctor A C) (X : C) where
  /-- The source object of the structural arrow. -/
  left : A
  /-- The structural arrow to the fixed target. -/
  hom : K.obj left ⟶ X

namespace StrictCostructuredArrow

variable [Bicategory.Strict A] [Bicategory.Strict C]
variable {K : StrictPseudofunctor A C} {X : C}

namespace Implementation

end Implementation

namespace Implementation

end Implementation

namespace Implementation

end Implementation

end StrictCostructuredArrow

end Bicategory

end CategoryTheory
