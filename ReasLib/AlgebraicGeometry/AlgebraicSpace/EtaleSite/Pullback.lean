/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.MorphismProperty.OverAdjunction
public import Mathlib.CategoryTheory.Sites.CoverLifting
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.Presentation
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.Spaces
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Pullback

/-!
# Pullback on the spaces-étale site

A morphism of algebraic spaces induces the base-change functor `V ↦ X ×_Y V` on the
étale sites of algebraic spaces, as `MorphismProperty.Over.pullback`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits CategoryTheory.MorphismProperty
open AlgebraicGeometry.AlgebraicSpace.ReasLibPullback

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

variable {S : Scheme.{u}}

/-- Fibre products of algebraic spaces over a scheme exist. -/
instance instHasPullbacks_algebraicSpace : HasPullbacks (AlgebraicSpace S) :=
  ReasLibPullback.instHasPullbacks

end AlgebraicGeometry.AlgebraicSpace
