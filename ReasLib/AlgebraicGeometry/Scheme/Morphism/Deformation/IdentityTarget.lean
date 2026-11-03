/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Deformation.PseudoTorsor

/-!
# Infinitesimal deformations with identity target thickening

When the target thickening is the identity, the prescribed conormal map vanishes and the
compatible local deformations are precisely the morphisms restricting to the original map.
-/

@[expose] public section

open CategoryTheory TopologicalSpace
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Hom.Deformation

variable {S X X' Y : Scheme.{u}}

end AlgebraicGeometry.Scheme.Hom.Deformation
