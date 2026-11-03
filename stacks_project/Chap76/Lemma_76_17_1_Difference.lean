/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.Deformation.Difference

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace Opposite
open AlgebraicGeometry.AlgebraicSpace.Thickening
open AlgebraicGeometry.AlgebraicSpace.Hom.Deformation
noncomputable section
universe u

namespace AlgebraicGeometry.AlgebraicSpace.Hom.Deformation

/-- Forget the additive structure of a sheaf on the small étale site. -/
abbrev forgetSpacesAddType {S : Scheme.{u}} (X : AlgebraicSpace S) :=
  EtaleAdditive.ForgetComparison.forgetAdd X

end AlgebraicGeometry.AlgebraicSpace.Hom.Deformation

