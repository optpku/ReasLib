/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.MorphismProperty.Comma
public import Mathlib.CategoryTheory.Sites.CoverLifting
public import Mathlib.CategoryTheory.Sites.PrecoverageToGrothendieck
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.SchemeFunctor
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Etale
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points
public import ReasLib.CategoryTheory.Sites.SpecialCocontinuous

/-!
# The étale site of algebraic spaces

The spaces-étale site has algebraic spaces étale over a fixed algebraic space as
objects, with covering families detected on points.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry MorphismProperty

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

/-- The étale site of algebraic spaces over `X`. -/
abbrev spacesEtaleSite {S : Scheme.{u}} (X : AlgebraicSpace S) :=
  MorphismProperty.Over
    (@AlgebraicGeometry.AlgebraicSpace.Etale S : MorphismProperty (AlgebraicSpace S)) ⊤ X

end AlgebraicGeometry.AlgebraicSpace
