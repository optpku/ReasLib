/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.Twist.Presentation
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.GradedSections.Grading
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.InvertiblePower.Graded
public import ReasLib.AlgebraicGeometry.Scheme.Module.Invertible.NonvanishingOpen

/-!
# The morphism to the projective spectrum of a section ring

An invertible module whose positive homogeneous nonvanishing opens cover a scheme determines a
canonical morphism to the projective spectrum of its tensor-power section ring.  The comparison
with integral twists is represented as a morphism of graded algebra sheaves.
-/

@[expose] public section

open AlgebraicGeometry
open CategoryTheory
open Opposite
open Scheme.Modules
open scoped AlgebraicGeometry DirectSum

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}}

namespace SectionRingProjComparison

variable {L : X.Modules} 

namespace IsCanonical

end IsCanonical

end SectionRingProjComparison

namespace IsSectionRingProjMap

end IsSectionRingProjMap

end AlgebraicGeometry.Scheme.Modules
