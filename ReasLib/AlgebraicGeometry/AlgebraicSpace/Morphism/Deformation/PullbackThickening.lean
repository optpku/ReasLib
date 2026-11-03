/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.Deformation.Action

/-!
# Pullback thickenings as a special case of infinitesimal deformations of maps

When `B` is a thickening `Z ⊂ Z'` and `Y` is the fibre product `Z ×_{Z'} Y'`, the
conormal comparison `A : a^* C_{Y/Y'} ⟶ C_{X/X'}` is uniquely determined by `a`,
compatible local lifts are morphisms over `Z'` restricting to `a`, and the acting
Hom sheaf is taken relative to `Ω_{Y/Z}`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TypeCat

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Hom.Deformation

variable {S : Scheme.{u}} {Z Z' X X' Y Y' : AlgebraicSpace S}

end AlgebraicGeometry.AlgebraicSpace.Hom.Deformation
