/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Pro.Sequential.CommonRefinement.Functoriality
public import ReasLib.CategoryTheory.Pro.Sequential.Quotient

/-!
# Functoriality of sequential pro-morphism classes

Postcomposition of sequential representatives descends to their common-refinement classes.  The
resulting operation retains the representative-level identity and composition laws and preserves
invertibility of the associated pro-morphism.
-/

@[expose] public section

open CategoryTheory

universe uC vC uD vD uE vE

namespace CategoryTheory.Pro.SequentialHom.Quotient

variable {C : Type uC} [Category.{vC} C]
variable {D : Type uD} [Category.{vD} D]
variable {X Y : ℕᵒᵖ ⥤ C}

end CategoryTheory.Pro.SequentialHom.Quotient
