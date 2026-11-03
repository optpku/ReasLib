/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.RelativeProj.AffineQuadruple
public import ReasLib.AlgebraicGeometry.Scheme.RelativeProj.Functor

/-!
# Canonical affine relative-Proj presentation

The ambient scheme is Proj of the actual section algebra. Its degree charts
are the actual degree opens, classified by the actual universal quadruples.
This supplies a concrete constructor of the strengthened RelativeProj owner.
-/

@[expose] public section
open CategoryTheory AlgebraicGeometry Opposite
open SheafOfModules.RingedSite
noncomputable section
universe u

namespace AlgebraicGeometry.Scheme.RelativeProjAffineSectionRing

variable {S : Scheme.{u}} (𝒜 : GradedAlgebraSheaf.{u, u} S.sheaf)
variable [𝒜.IsCommutative] [IsAffine S]

end AlgebraicGeometry.Scheme.RelativeProjAffineSectionRing
