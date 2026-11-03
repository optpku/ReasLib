/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.Twist.Presentation
public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.Twist.Basic
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Cohomology

/-!
# Regularity for chosen twists on a projective spectrum

This leaf defines cohomological regularity for an explicit integral twist family. The
presentation API is a thin specialization to its actual twist family. The cohomological
bound is an input, so the same predicate applies to the canonical twists on standard
projective spaces without requiring the extra data of a universal twist presentation.
-/

@[expose] public section

open AlgebraicGeometry
open CategoryTheory
open CategoryTheory.Limits
open CategoryTheory.MonoidalCategory

noncomputable section

universe u

namespace AlgebraicGeometry

variable {A sigma : Type u} [CommRing A] [SetLike sigma A] [AddSubgroupClass sigma A]
variable {calA : Nat -> sigma} [GradedRing calA]
variable [MonoidalCategory (Proj calA).Modules]

namespace ProjTwistPresentation

end ProjTwistPresentation

end AlgebraicGeometry
