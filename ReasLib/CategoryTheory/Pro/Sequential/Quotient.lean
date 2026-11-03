/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Pro.Sequential.CommonRefinement

/-!
# Composition of sequential pro-morphism classes

Common-refinement classes of monotone sequential representatives carry canonical identity and
composition operations.  This is the proof-independent presentation layer for constructions that
must descend from representatives before the comparison with actual `Pro` morphisms is upgraded
to an equivalence.
-/

@[expose] public section

open CategoryTheory

universe u v

namespace CategoryTheory.Pro.SequentialHom

variable {C : Type u} [Category.{v} C]
variable {X Y Z : ℕᵒᵖ ⥤ C}

namespace Equivalent

end Equivalent

namespace Quotient

end Quotient

end CategoryTheory.Pro.SequentialHom
