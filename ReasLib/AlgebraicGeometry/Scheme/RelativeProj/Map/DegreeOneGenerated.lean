/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.RelativeProj.Map.ClosedImmersion
public import ReasLib.RingTheory.GradedAlgebra.GeneratedBy

/-!
# Relative projective-spectrum maps from degree-one-generated affine models

This file gives the affine-local degree-one-generation condition for relative
projective-spectrum maps and its consequence for integral-twist comparisons.
-/

@[expose] public section

open CategoryTheory
open AlgebraicGeometry.Scheme.Hom

noncomputable section

universe u

namespace AlgebraicGeometry

section

variable {S X Y : Scheme.{u}}
variable {pX : X ⟶ S} {pY : Y ⟶ S}
variable (P𝒜 : RelativeProjPresentation pX)
variable (Pℬ : RelativeProjPresentation pY)

namespace RelativeProjMap

namespace HasDegreeOneGeneratedAffineModels

end HasDegreeOneGeneratedAffineModels

end RelativeProjMap

end

end AlgebraicGeometry
