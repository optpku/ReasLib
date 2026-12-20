/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Skyscraper
public import ReasLib.CategoryTheory.Adjunction.Pi
public import Mathlib.CategoryTheory.Monad.Adjunction
public import Mathlib.Tactic.CrossRefAttribute

/-!
# The Godement monad on module sheaves

For a ringed space `X`, pullback to every point is left adjoint to the corresponding
skyscraper-module functor.  Taking the product of these right adjoints gives one adjunction
between `X.Modules` and the category of point-indexed stalk modules.  Its induced monad is the
canonical Godement step.  Keeping the adjunction and monad as the data owners supplies the unit
and multiplication needed by the functorial cosimplicial resolution.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.Godement

/-- The category of families of modules over all stalk rings of `X`. -/
@[stacks 0FKS "point-indexed stalk modules"]
abbrev Discrete (X : RingedSpace.{u}) :=
  ∀ x : X, ModuleCat.{u} (RingCat.of (X.presheaf.stalk x))

/-- Pull an `𝒪_X`-module back to every point of `X`. -/
@[stacks 0FKS "pullback to the discrete family of points"]
noncomputable abbrev toDiscrete (X : RingedSpace.{u}) : X.Modules ⥤ Discrete X :=
  Functor.pi' fun x : X ↦ RingedSpace.Module.pointPullbackFunctor x

/-- Form the product of the skyscraper modules associated to a family of stalk modules. -/
@[stacks 0FKS "product of skyscraper modules"]
noncomputable abbrev fromDiscrete (X : RingedSpace.{u}) : Discrete X ⥤ X.Modules :=
  Functor.pi (fun x : X ↦ RingedSpace.Module.Skyscraper.functor x) ⋙
    Limits.Pi.functor X

end AlgebraicGeometry.RingedSpace.Godement
