/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FinitePart.Basic
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points.Comparison
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

/-! # Base change of finite-part sheaves -/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits Opposite TypeCat

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

/-- The identification `T ×_{Y'} X' ≅ T ×_Y X` induced by a fibre product square of
algebraic spaces over `S`. -/
def fiberIso {S : Scheme.{u}} {X X' Y Y' T : AlgebraicSpace S}
    {fX : X ⟶ Y} {fX' : X' ⟶ Y'} {pX : X' ⟶ X} {pY : Y' ⟶ Y}
    (h : IsPullback pX fX' fX pY) (a' : T ⟶ Y') :
    pullback a' fX' ≅ pullback (a' ≫ pY) fX :=
  ((IsPullback.of_hasPullback a' fX').flip.paste_horiz h).flip.isoPullback

namespace FinitePart.Point

end FinitePart.Point

end AlgebraicGeometry.AlgebraicSpace
