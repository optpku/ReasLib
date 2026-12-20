/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.IdealMul

/-!
# Lifts of an `𝒪_X`-linear map along a first-order thickening

An `𝒪_{X'}`-linear lift of `φ : i^* ℱ' ⟶ i^* 𝒢'` is a map `φ' : ℱ' ⟶ 𝒢'` whose inverse
image is `φ`. Along a first-order thickening, `Hom_{𝒪_X}(ℱ, ℐ𝒢')` acts by adding the
corresponding map into `ℐ𝒢'`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive
open AlgebraicGeometry.RingedSpace
open AlgebraicGeometry.RingedSpace (Modules)
open AlgebraicGeometry.RingedSpace.Hom
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.Hom

variable {X X' : RingedSpace.{u}} {i : X ⟶ X'}

namespace ModuleMap

/-- An `𝒪_{X'}`-linear lift of an `𝒪_X`-linear map `φ : i^* ℱ' ⟶ i^* 𝒢'`. -/
structure Lift (F' G' : X'.Modules) (φ : (i^*).obj F' ⟶ (i^*).obj G') where
  /-- The underlying `𝒪_{X'}`-module morphism `ℱ' ⟶ 𝒢'`. -/
  hom : F' ⟶ G'
  /-- Inverse image along `i` recovers `φ`. -/
  restrict : (i^*).map hom = φ

namespace Lift

variable {F' G' : X'.Modules} {φ : (i^*).obj F' ⟶ (i^*).obj G'}

/-- Assemble a lift of `φ` from an `𝒪_{X'}`-module map whose inverse image is `φ`. -/
def of (hom : F' ⟶ G') (restrict : (i^*).map hom = φ) : Lift F' G' φ where
  hom := hom
  restrict := restrict

variable [IsFirstOrderThickening i]

end Lift

end ModuleMap

end AlgebraicGeometry.RingedSpace.Hom
