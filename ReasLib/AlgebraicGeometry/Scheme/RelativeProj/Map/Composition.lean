/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.RelativeProj.Map.Basic

/-!
# Composition of maps between relative projective spectra

This file constructs the composite domain, restricted morphism, and degreewise twist comparison
for composable maps between relative projective spectra.
-/

@[expose] public section

open CategoryTheory
open AlgebraicGeometry.Scheme.Hom

noncomputable section

universe u

namespace AlgebraicGeometry

namespace RelativeProjMap

variable {S X Y Z : Scheme.{u}}
variable {pX : X ⟶ S} {pY : Y ⟶ S} {pZ : Z ⟶ S}
variable
  {P𝒜 : RelativeProjPresentation pX}
  {Pℬ : RelativeProjPresentation pY}
  {P𝒞 : RelativeProjPresentation pZ}

end RelativeProjMap

end AlgebraicGeometry
