/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.RelativeProj.AffineSectionRing
public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.Twist.GradedMap

/-!
# Componentwise maps of graded section rings

Degreewise additive maps induce additive maps of section rings. Unit and
multiplication laws package the same map as a graded ring homomorphism.
-/

@[expose] public section
open CategoryTheory AlgebraicGeometry
open SheafOfModules.RingedSite
open scoped DirectSum
noncomputable section
universe u

namespace AlgebraicGeometry.Scheme.RelativeProjAffineSectionRing.SectionMap

variable {T U : Scheme.{u}}
variable (A : GradedAlgebraSheaf.{u, u} T.sheaf)
variable (B : GradedAlgebraSheaf.{u, u} U.sheaf)
variable [hA : A.IsCommutative] [hB : B.IsCommutative]
variable (f : ∀ n, RingedSpace.GradedAlgebraSections.degree A n →+
  RingedSpace.GradedAlgebraSections.degree B n)

end AlgebraicGeometry.Scheme.RelativeProjAffineSectionRing.SectionMap

