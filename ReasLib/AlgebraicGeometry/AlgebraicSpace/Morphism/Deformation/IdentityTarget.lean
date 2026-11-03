/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.Deformation.Sections

/-!
# Infinitesimal deformations with identity target thickening

When the target thickening is the identity, the prescribed conormal map vanishes
and the compatible local deformations are the morphisms over `B` that restrict
to the original map.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Hom.Deformation

variable {S : Scheme.{u}} {B X X' Y : AlgebraicSpace S}

end AlgebraicGeometry.AlgebraicSpace.Hom.Deformation
