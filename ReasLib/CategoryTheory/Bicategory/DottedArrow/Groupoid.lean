/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Bicategory.LocallyGroupoid
public import ReasLib.CategoryTheory.Bicategory.DottedArrow.Construction

/-!
# Dotted arrows in locally groupoidal bicategories

This module re-exports the category of diagonal fillers of a fixed 2-commutative
square together with the locally groupoidal bicategory interface. In a locally
groupoidal bicategory, every 2-morphism between two diagonals is invertible in the
ambient hom-category.
-/

@[expose] public section

open scoped CategoryTheory.Bicategory

universe w v u

namespace CategoryTheory

open Bicategory

namespace DottedArrow

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.IsLocallyGroupoid B]
variable {T X Y : B} {y : T ⟶ Y} {p : X ⟶ Y}
variable (sq : Bicategory.PseudoPullbackCone y p)

end DottedArrow

end CategoryTheory
