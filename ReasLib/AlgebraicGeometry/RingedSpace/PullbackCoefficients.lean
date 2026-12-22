/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Definition

/-!
# Coefficients of a morphism of ringed spaces

The inverse image of the structure sheaf is the source of the structure
map, both for the de Rham complex and for the cotangent complex.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.RingedSpace

/-- The inverse image of the structure sheaf along a morphism of ringed spaces. -/
noncomputable abbrev pullbackCoefficients {X S : RingedSpace.{u}} (f : X ⟶ S) :
    TopCat.Sheaf CommRingCat.{u} X :=
  (TopCat.Sheaf.pullback CommRingCat.{u} f.hom.base).obj S.sheaf

end AlgebraicGeometry.RingedSpace
