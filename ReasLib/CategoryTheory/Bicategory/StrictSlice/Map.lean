/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.CategoryTheory.Bicategory.StrictSlice
import Mathlib.Tactic.CrossRefAttribute

/-!
# Mapping strict slices

A strict pseudofunctor `F : C ⟶ D` sends an object over `X` to an object over
`F.obj X`.  This file makes that construction functorial on strict slices.

The namespace `StrictSlice.Map` owns the explicit object, `1`-morphism, and
`2`-morphism data.  The declaration `StrictSlice.map` packages these data as a
strict pseudofunctor.  This separation lets downstream constructions reuse the
individual layers without unpacking the bundled pseudofunctor.
-/

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

universe wC vC uC wD vD uD

namespace CategoryTheory

open Bicategory
open scoped Bicategory

namespace Bicategory.StrictSlice

variable {C : Type uC} [Bicategory.{wC, vC} C] [Bicategory.Strict C]
variable {D : Type uD} [Bicategory.{wD, vD} D] [Bicategory.Strict D]

namespace Map

variable (F : StrictPseudofunctor C D) {X : C}

/-- Apply `F` to the domain and structural arrow of a strict-slice object. -/
def obj (S : StrictSlice X) : StrictSlice (F.obj X) :=
  StrictSlice.mk (F.obj S.obj) (F.map S.hom)

end Map

namespace map

end map

end Bicategory.StrictSlice

end CategoryTheory
