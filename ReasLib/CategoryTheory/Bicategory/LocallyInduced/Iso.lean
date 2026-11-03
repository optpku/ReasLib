/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Bicategory.LocallyInduced.Morphisms
import Mathlib.Tactic.CrossRefAttribute

/-!
# Ambient isomorphisms for locally induced homs

The locally induced bicategory keeps all ambient `2`-cells between selected `1`-morphisms, but a
hom-category is still represented by a full-subcategory wrapper.  This leaf owns the canonical
projection from an isomorphism in that hom-category to its ambient isomorphism.
-/

@[expose] public section

namespace CategoryTheory.Bicategory.LocallyInducedBicategory

open CategoryTheory
open scoped CategoryTheory.Bicategory

universe w v u u'

variable {B : Type u'}
variable {C : Type u} [Bicategory.{w, v} C]
variable {F : B → C} {Q : HomProperty F} [Q.IsMultiplicative]

namespace Iso

end Iso

end CategoryTheory.Bicategory.LocallyInducedBicategory
