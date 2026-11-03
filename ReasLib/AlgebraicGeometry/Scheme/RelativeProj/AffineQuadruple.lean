/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.RelativeProj.AffineSectionMap
public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.Twist.CanonicalPower

/-!
# The canonical universal quadruple on an affine relative-Proj degree chart

The structure map, line module and homogeneous maps are all specified. The
homogeneous map is a/1, restricted to the degree open, and expressed in tensor
powers through the inverse of actual localized multiplication.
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
