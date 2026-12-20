/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Tactic.CrossRefAttribute
public import Mathlib.CategoryTheory.Bicategory.LocallyGroupoid
public import ReasLib.CategoryTheory.Bicategory.DottedArrow.Factorization.RightFactor.Pasting.Basic
public import Mathlib.CategoryTheory.IsoCat
public import ReasLib.CategoryTheory.Fibered.InGroupoids.Fibers

/-!
# Squares for factoring a dotted-arrow problem

In a locally groupoidal bicategory, `DottedArrowPasting.outerSquare` packages a
2-commutative rectangle whose right edge is a composite `f ≫ g`.
`DottedArrowPasting.middleSquare` composes the top edge with `f` and uses `g` as
the right edge, transporting the outer comparison along the inverse associator.
A diagonal filler of the middle square then determines `DottedArrowPasting.leftSquare`,
with that diagonal as its bottom edge and the filler's upper triangle as its comparison.
-/

@[expose] public section

open scoped CategoryTheory.Bicategory

universe w v u

namespace CategoryTheory

open Bicategory

section CompositionPasting

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.IsLocallyGroupoid B]
variable {S T X Y Z : B}
variable (x : S ⟶ X) (j : S ⟶ T) (f : X ⟶ Y) (g : Y ⟶ Z) (z : T ⟶ Z)
variable (γ : j ≫ z ≅ x ≫ f ≫ g)

namespace DottedArrowPasting

/-
The source diagram and its two factored squares are

                              x                          f
                   S ─────────────────▶ X ─────────────────────────▶ Y
                   │                                                │
                 j │                                                │ g
                   ▼                                                ▼
                   T ─────────────────────── z ─────────────────────▶ Z
                   T ┈┈┈┈┈┈ dotted outer arrow ┈┈┈┈┈┈┈▶ X

                              x ≫ f
                   S ──────────────────────────────────────────────▶ Y
                   │                                                │
                 j │                                                │ g
                   ▼                                                ▼
                   T ─────────────────────── z ─────────────────────▶ Z
                   T ┈┈┈┈ dotted middle arrow d.arrow ┈┈┈┈┈┈┈┈▶ Y

                              x
                   S ─────────────────▶ X
                   │                    │
                 j │                    │ f
                   ▼                    ▼
                   T ─────────────────▶ Y
                           d.arrow
                   T ┈┈┈┈┈┈ dotted left arrow ┈┈┈┈┈┈┈┈▶ X

The chosen outer comparison is γ : j ≫ z ≅ x ≫ f ≫ g. The middle comparison is γ followed by
the inverse associator, and the left comparison is d.left.
-/

/-- The outer `2`-commutative rectangle associated to a composable pair of right edges. -/
def outerSquare :
    Bicategory.PseudoPullbackCone z (f ≫ g) where
  pt := S
  fst := j
  snd := x
  iso := γ

/-- The middle square obtained by factoring the right edge f ≫ g of outerSquare. -/
def middleSquare :
    Bicategory.PseudoPullbackCone z g :=
  Bicategory.PseudoPullbackCone.factorRight (outerSquare x j f g z γ)

/-- The left square determined by a fixed middle dotted arrow. -/
def leftSquare (d : DottedArrow (middleSquare x j f g z γ)) :
    Bicategory.PseudoPullbackCone d.arrow f :=
  DottedArrow.leftFactorSquare (outerSquare x j f g z γ) d

end DottedArrowPasting

end CompositionPasting

end CategoryTheory
