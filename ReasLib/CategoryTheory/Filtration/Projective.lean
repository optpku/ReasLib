/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Filtration.GradedPiece
public import ReasLib.CategoryTheory.Filtration.Category
public import ReasLib.CategoryTheory.Filtration.ZeroObject
public import Mathlib.CategoryTheory.Preadditive.Projective.Basic

/-!
# Filtered Projective Objects

A filtered object is filtered projective if all its integer-indexed associated graded pieces
are projective in the ambient category. This condition applies to arbitrary filtered objects
and restricts to the same criterion on finite filtered objects.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open scoped ZeroObject

universe v u

namespace CategoryTheory

namespace DecreasingFilteredObject

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] [HasCokernels C]

/-- A filtered object is filtered projective when every associated graded piece is projective. -/
class IsFilteredProjective (I : DecreasingFilteredObject C) : Prop where
  /-- Every graded piece of a filtered-projective object is projective. -/
  projective (p : ℤ) : Projective (I.gradedPiece p)

attribute [instance] IsFilteredProjective.projective

end DecreasingFilteredObject

end CategoryTheory
