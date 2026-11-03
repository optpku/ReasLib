/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Lift.Relative
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Thickening.Flat

/-!
# Relative Hom-action on lifts of module maps

Along a strict morphism of first-order thickenings, if `𝒢'` is flat over `S'`,
`Hom_{𝒪_X}(ℱ, 𝒢 ⊗_{𝒪_X} f^* 𝒥)` acts on `𝒪_{X'}`-linear lifts of `φ : ℱ ⟶ 𝒢` by
postcomposition with the comparison `𝒢 ⊗ f^* 𝒥 ⟶ ℐ𝒢'`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.MonoidalCategory
open AlgebraicGeometry.RingedSpace
open AlgebraicGeometry.RingedSpace (Modules)
open AlgebraicGeometry.RingedSpace.Hom
open AlgebraicGeometry.RingedSpace.Hom.ModuleMap
open AlgebraicGeometry.RingedSpace.Hom.ModuleMap.Lift
open scoped AlgebraicGeometry

noncomputable section

universe u

open AlgebraicGeometry.RingedSpace.Thickening.Hom
open AlgebraicGeometry.RingedSpace.Thickening.Hom.ModuleMap

