/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FinitePart.BaseChange
public import stacks_project.Chap79.Lemma_79_12_2_FinitePart

/-! # Finite-part sheaves and their base-change comparison -/

open CategoryTheory AlgebraicGeometry AlgebraicSpace Limits Opposite TypeCat

universe u

#check (AlgebraicGeometry.AlgebraicSpace.fiberIso :
  ∀ {S : Scheme.{u}} {X X' Y Y' T : AlgebraicSpace S}
    {fX : X ⟶ Y} {fX' : X' ⟶ Y'} {pX : X' ⟶ X} {pY : Y' ⟶ Y}
    (h : IsPullback pX fX' fX pY) (a' : T ⟶ Y'),
    pullback a' fX' ≅ pullback (a' ≫ pY) fX)

