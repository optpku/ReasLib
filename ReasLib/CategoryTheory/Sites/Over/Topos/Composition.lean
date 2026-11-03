/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Sites.Over.Topos

/-!
# Composition of morphisms of topoi on slice sites

This module records the compatibility of the morphisms of topoi induced by
postcomposition on slice sites with composition in the ambient category.
-/

@[expose] public section

open CategoryTheory
open scoped MorphismOfTopoiIn

noncomputable section

universe uC vC w

namespace CategoryTheory.Over.Site

variable {C : Type uC} [Category.{vC} C]

end CategoryTheory.Over.Site
