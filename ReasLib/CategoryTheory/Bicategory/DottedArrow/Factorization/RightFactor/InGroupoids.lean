/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.CategoryTheory.Bicategory.DottedArrow.Groupoid
public import ReasLib.CategoryTheory.Bicategory.DottedArrow.Factorization.RightFactor.Basic
public import ReasLib.CategoryTheory.Functor.MappingPath.InGroupoids

/-!
# Right-edge factorization in locally groupoidal bicategories

This module re-exports dotted-arrow categories and the constructions for factoring a
square's right edge, together with the mapping-path interface for functors between
groupoids. The dotted-arrow exports include the square with right edge `f` determined
by a filler of the square with right edge `g`, for an original right edge `f ≫ g`.
-/

@[expose] public section

open scoped CategoryTheory.Bicategory

universe w v u

namespace CategoryTheory

open Bicategory

namespace DottedArrow

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.IsLocallyGroupoid B]
variable {T X Y Z : B} {z : T ⟶ Z} {f : X ⟶ Y} {g : Y ⟶ Z}
variable (sq : Bicategory.PseudoPullbackCone z (f ≫ g))

namespace Factorization

end Factorization

end DottedArrow

end CategoryTheory
