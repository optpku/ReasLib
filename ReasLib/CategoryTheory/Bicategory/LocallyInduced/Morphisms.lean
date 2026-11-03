/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Bicategory.LocallyInduced.Construction
import Mathlib.Tactic.CrossRefAttribute

/-!
# Morphism constructors and extensionality for locally induced bicategories

This leaf owns the small constructor and extensionality API for selected 1-morphisms, ambient
2-morphisms, and their 2-isomorphisms. It keeps downstream code independent of the
full-subcategory implementation used by the bicategory construction.
-/

@[expose] public section

namespace CategoryTheory.Bicategory.LocallyInducedBicategory

open CategoryTheory ObjectProperty
open scoped CategoryTheory.Bicategory

universe w v u u'

variable {B : Type u'}
variable {C : Type u} [Bicategory.{w, v} C]
variable {F : B → C} {Q : HomProperty F} [Q.IsMultiplicative]

end CategoryTheory.Bicategory.LocallyInducedBicategory
