/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.CategoryTheory.Bicategory.StrictCostructuredArrow.Basic

/-!
# Strict slices of a strict bicategory

`StrictSlice X` is the identity-pseudofunctor specialization of the generic
strict costructured-arrow construction.  This module supplies the conventional
slice-object, map, and cell interfaces; generic infrastructure is owned by
`StrictCostructuredArrow`.
-/

@[expose] public section

universe wC vC uC

namespace CategoryTheory

open Bicategory
open scoped Bicategory

namespace Bicategory

variable {C : Type uC} [Bicategory.{wC, vC} C]

/-- The strict slice bicategory over `X`. -/
def StrictSlice [Bicategory.Strict C] (X : C) :=
  StrictCostructuredArrow (StrictPseudofunctor.id C) X

namespace StrictSlice

variable [Bicategory.Strict C] {X : C}

/-- Construct an object of a strict slice from its domain and structural arrow. -/
def mk (obj : C) (hom : obj ⟶ X) : StrictSlice X :=
  ⟨obj, hom⟩

/-- The domain object of an object of a strict slice. -/
abbrev obj (S : StrictSlice X) : C :=
  S.left

/-- The structural arrow of an object of a strict slice. -/
abbrev hom (S : StrictSlice X) : S.obj ⟶ X :=
  StrictCostructuredArrow.hom S

namespace Hom

namespace Implementation

end Implementation

end Hom

namespace Hom₂

namespace Implementation

end Implementation

end Hom₂

end StrictSlice

end Bicategory

end CategoryTheory
