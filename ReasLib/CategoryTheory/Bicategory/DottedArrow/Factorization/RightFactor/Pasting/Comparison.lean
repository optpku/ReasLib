/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Functor.Const
public import ReasLib.CategoryTheory.Bicategory.DottedArrow.Factorization.RightFactor.Pasting.Basic

/-!
# Comparison for pasting right factorizations

This module re-exports right-factorization pasting and constant functors. For a
pseudopullback cone over `f ≫ g`, the pasting construction composes the
right-hand isomorphism of the right-factor dotted arrow with the right-hand
isomorphism of the left-factor dotted arrow whiskered by `g`. The associator
then identifies the target with the composite through `f ≫ g`.
-/

@[expose] public section

open scoped CategoryTheory.Bicategory

universe w v u

namespace CategoryTheory

open Bicategory

namespace DottedArrow

variable {B : Type u} [Bicategory.{w, v} B]
variable {T X Y Z : B} {z : T ⟶ Z} {f : X ⟶ Y} {g : Y ⟶ Z}
variable (sq : Bicategory.PseudoPullbackCone z (f ≫ g))

section FactorPasteNatIsoImplementation

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace Implementation

end Implementation

end FactorPasteNatIsoImplementation

end DottedArrow

end CategoryTheory
