/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.Bicategory.Basic

/-!
# Pasting invertible bicategorical squares

This module owns the shape-independent horizontal pasting operation for two
invertible `2`-commutative squares. Specialized cone and dotted-arrow
constructions should reuse this datum instead of repeating the associator and
whiskering composite.
-/

@[expose] public section

open scoped CategoryTheory.Bicategory

universe w v u

namespace CategoryTheory.Bicategory

variable {C : Type u} [Bicategory.{w, v} C]

/-- Horizontally paste two invertible `2`-commutative squares sharing the
middle edge `k`.

Given `φ : p ≫ g ≅ q ≫ k` and `ψ : k ≫ h ≅ r ≫ l`, the result compares
`p ≫ (g ≫ h)` with `(q ≫ r) ≫ l`, with all reassociation made explicit. -/
def pasteSquareIso
    {A B D E F G : C}
    {p : A ⟶ B} {g : B ⟶ D} {q : A ⟶ E} {k : E ⟶ D}
    {h : D ⟶ G} {r : E ⟶ F} {l : F ⟶ G}
    (φ : p ≫ g ≅ q ≫ k) (ψ : k ≫ h ≅ r ≫ l) :
    p ≫ (g ≫ h) ≅ (q ≫ r) ≫ l :=
  (α_ p g h).symm ≪≫ whiskerRightIso φ h ≪≫ α_ q k h ≪≫
    whiskerLeftIso q ψ ≪≫ (α_ q r l).symm

/- Data and axiom audit (mathlib 4.32):

`pasteSquareIso` is a deterministic composite of associator, whiskering, and
isomorphism-composition data from the ambient bicategory. The deferred
statements expose its projections and associativity and introduce no data. -/

end CategoryTheory.Bicategory
