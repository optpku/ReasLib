/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Bicategory.Pseudofunctor.Naturality.Evaluation.At.Basic

/-!
# Component API for strong transformations

Evaluation of isomorphisms between strong transformations and objectwise coherence formulas.
-/

@[expose] public section

universe wB vB uB wD vD uD

namespace CategoryTheory

open scoped Bicategory Pseudofunctor.StrongTrans

namespace Pseudofunctor.StrongTrans

variable {B : Type uB} [Bicategory.{wB, vB} B]

section IsoApp

variable {D : Type uD} [Bicategory.{wD, vD} D]
variable {F G : Pseudofunctor B D}

end IsoApp

section CatNaturality

variable {F G : Pseudofunctor B Cat.{vD, uD}}

end CatNaturality

end Pseudofunctor.StrongTrans

end CategoryTheory
