/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Pullback.Composition
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Pullback.Differentials
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Pullback.Sections
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Sheaf

/-!
# Presheaf of relative differential sections

The relative differential sheaf of an object over a scheme gives a presheaf of additive groups
on the opposite of the over-category.
-/

@[expose] public section

open CategoryTheory
open AlgebraicGeometry
open RingedSpace.Hom.Differentials
open scoped AlgebraicGeometry RelativeDerivation

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.RelativeDifferentials

/-- The additive group of global sections of `Ω[T/S]` for an object `T ⟶ S`. -/
def overObject (S : Scheme.{u}) (U : Over S) : AddCommGrpCat.{u} :=
  RingedSpace.moduleGlobalSections (Ω[U.hom.toShHom])

end AlgebraicGeometry.Scheme.RelativeDifferentials
