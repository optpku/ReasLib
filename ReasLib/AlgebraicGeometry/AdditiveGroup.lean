/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Algebra.Category.Grp.EquivalenceGroupAddGroup
public import ReasLib.AlgebraicGeometry.AffineSpace.AdditiveGroup

/-!
# The additive group scheme

This module constructs the additive affine line as a commutative group scheme, identifies its
integral polynomial model, and describes its relative functor of points by global sections.
-/

@[expose] public noncomputable section

open CategoryTheory Opposite
open CategoryTheory.Limits CategoryTheory.MonoidalCategory
  CategoryTheory.CartesianMonoidalCategory
open scoped AlgebraicGeometry CategoryTheory.MonObj

namespace AlgebraicGeometry.AdditiveGroup

universe u

/-- The group-valued functor of additive global sections over a base scheme. -/
def points (S : Scheme.{u}) : (Over S)ᵒᵖ ⥤ GrpCat.{u} :=
  (Over.forget S).op ⋙ Scheme.Γ ⋙ forget₂ CommRingCat RingCat ⋙
    forget₂ RingCat AddCommGrpCat ⋙ AddCommGrpCat.toCommGrp ⋙
      forget₂ CommGrpCat GrpCat

end AlgebraicGeometry.AdditiveGroup
