/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Differentials
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Definition
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Relative differentials for morphisms of ringed spaces

This file specializes relative derivations and differentials to a morphism `f : X ⟶ S` of
ringed spaces.  It provides named API for the represented derivation functor and reserves
`Ω[f]` and `d[f]` as concise notation for its canonical owner objects.
-/

@[expose] public section

open CategoryTheory TopCat TopologicalSpace
open AlgebraicGeometry
open TopCat.Sheaf
open scoped AlgebraicGeometry RelativeDerivation

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.Hom

variable {X S : RingedSpace.{u}}

/-- The type of `S`-derivations from `𝒪_X` to an `𝒪_X`-module `F`. -/
@[stacks 08RT "relative derivations"]
abbrev derivations (f : X ⟶ S) (F : X.Modules) : Type _ :=
  SheafOfModules.RelativeDerivation
    (J := Opens.grothendieckTopology X)
    (inverseImageStructureSheafHomComm f) F

/-- The sheaf of relative differentials `Ω_{X/S}` of a morphism of ringed spaces. -/
@[stacks 08RT "relative differentials"]
abbrev differentials (f : X ⟶ S) : X.Modules :=
  TopCat.Sheaf.relativeDifferentials
    (inverseImageStructureSheafHomComm f)

/-- The universal `S`-derivation `d_{X/S} : 𝒪_X ⟶ Ω_{X/S}`. -/
@[stacks 08RT "universal derivation"]
abbrev universalDerivation (f : X ⟶ S) :
    derivations f (differentials f) :=
  TopCat.Sheaf.relativeDifferential
    (inverseImageStructureSheafHomComm f)

/-- The morphism `Ω_{X/S} ⟶ F` represented by an `S`-derivation into `F`. -/
@[stacks 08RT "derivation descent"]
abbrev differentialDesc (f : X ⟶ S) {F : X.Modules}
    (D : derivations f F) : differentials f ⟶ F :=
  TopCat.Sheaf.relativeDifferentialDesc
    (inverseImageStructureSheafHomComm f) D

end AlgebraicGeometry.RingedSpace.Hom

namespace AlgebraicGeometry.RingedSpace

variable {X S : RingedSpace.{u}}

/-- `Ω[f]` is the sheaf of relative differentials `Ω_{X/S}` for a morphism of ringed spaces. -/
scoped[AlgebraicGeometry] notation3:max "Ω[" f "]" =>
  RingedSpace.Hom.differentials f

/-- `d[f]` is the universal derivation attached to a morphism of ringed spaces. -/
scoped[AlgebraicGeometry] notation3:max "d[" f "]" =>
  RingedSpace.Hom.universalDerivation f

end AlgebraicGeometry.RingedSpace
