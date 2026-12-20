/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Lambda
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FunctorOfPoints
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Etale

/-!
# Residue-field cardinal bound of an algebraic space

The cardinal bound of an algebraic space is computed on any surjective étale
scheme presentation.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped Cardinal

namespace AlgebraicGeometry.AlgebraicSpace

/-- The cardinal `lambda X` of an algebraic space, as `lambda` of a chosen scheme
presenting `X` by a representable étale locally-surjective atlas. -/
noncomputable def lambda {S : Scheme.{u}} (X : AlgebraicSpace S) : Cardinal.{u} :=
  Scheme.lambda (Classical.choose X.atlas).left

end AlgebraicGeometry.AlgebraicSpace
