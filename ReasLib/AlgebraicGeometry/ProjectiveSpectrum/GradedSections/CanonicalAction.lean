/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.GradedSections
public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.Module.Associated.Functorial
public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.Twist.BasicOpen
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Cohomology.Map

/-!
# Canonical graded action on twisted cohomology

The homogeneous action of a graded ring on truncated global sections of tensor twists is
specified by the associated-sheaf morphisms induced by multiplication.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.MonoidalCategory
open scoped DirectSum

noncomputable section

universe u

namespace AlgebraicGeometry.Proj

variable {A : Type u} [CommRing A]
variable (𝒜 : ℕ → Submodule ℤ A) [GradedAlgebra 𝒜]
variable (F : (Proj 𝒜).Modules) (k : ℤ)

namespace IsCanonicalTruncatedTwistCohomologyAction

end IsCanonicalTruncatedTwistCohomologyAction

end AlgebraicGeometry.Proj
