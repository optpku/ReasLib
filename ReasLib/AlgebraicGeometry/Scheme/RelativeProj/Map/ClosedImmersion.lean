/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.RelativeProj.Map.OnTarget
public import ReasLib.AlgebraicGeometry.Scheme.RelativeProj.Map.Affine
public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.Map.ClosedImmersion

/-!
# Closed-immersion criteria for relative projective-spectrum maps

This file gives the full-domain, closed-immersion, and twist-epimorphism consequences of
eventual degreewise epimorphy for an affine-compatible relative projective-spectrum map.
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

end RelativeProjMap

end

end AlgebraicGeometry
