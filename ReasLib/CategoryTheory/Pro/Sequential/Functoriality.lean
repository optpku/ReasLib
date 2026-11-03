/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Pro.Sequential.Presentation

/-!
# Functoriality of sequential pro-morphism representatives

Sequential representatives can be postcomposed with any functor without changing their monotone
reindexing. This leaf keeps that concrete operation separate from the quotient comparison and from
special constructors such as shifts.
-/

@[expose] public section

open CategoryTheory Opposite

universe uC vC uD vD uE vE

namespace CategoryTheory.Pro.SequentialHom

variable {C : Type uC} [Category.{vC} C]
variable {D : Type uD} [Category.{vD} D]
variable {X Y : ℕᵒᵖ ⥤ C}

end CategoryTheory.Pro.SequentialHom
