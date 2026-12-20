/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.CommSq
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Isomorphism calculus for commutative squares

This leaf gives rewriting-oriented forms of a commutative square whose vertical maps are
isomorphisms.  Mathlib's `CommSq.vert_inv` packages the inverted square; the equations here
make its naturality and conjugation consequences directly available to applications.
-/

@[expose] public section

namespace CategoryTheory.CommSq.Iso

universe v u

variable {C : Type u} [Category.{v} C]
variable {W X Y Z : C}
variable {f : W ⟶ X} {g : Y ⟶ Z}
variable {e : W ≅ Y} {e' : X ≅ Z}

/-- A commutative square whose vertical maps are isomorphisms identifies its horizontal
maps as objects of the arrow category. -/
noncomputable def arrowIso (top : W ⟶ X) (bottom : Y ⟶ Z)
    (left : W ⟶ Y) (right : X ⟶ Z) [IsIso left] [IsIso right]
    (sq : CommSq top left right bottom) : Arrow.mk top ≅ Arrow.mk bottom :=
  Arrow.isoMk' top bottom (asIso left) (asIso right) sq.w.symm

end CategoryTheory.CommSq.Iso
