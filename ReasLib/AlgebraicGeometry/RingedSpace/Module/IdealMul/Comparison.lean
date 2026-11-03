/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Pullback.Monoidal
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.IdealMul
public import ReasLib.AlgebraicGeometry.RingedSpace.Morphism.Thickening.FirstOrder

/-!
# Canonical maps `ℐ ⊗ F ⟶ ℐ F'` and `f^* 𝒥 ⊗ F ⟶ ℐ F'`

Along a first-order thickening, the kernel-ideal action on `F'` pulls back to an
`𝒪_X`-map `ℐ ⊗ F ⟶ ℐ F'`. A morphism of first-order thickenings then supplies the
canonical comparison `f^* 𝒥 ⊗ F ⟶ ℐ F'` by tensoring `sourceIdealMap` with `F`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.MonoidalCategory
open AlgebraicGeometry.RingedSpace
open AlgebraicGeometry.RingedSpace (Modules)
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.Hom

variable {X X' : RingedSpace.{u}} (i : X ⟶ X') [IsFirstOrderThickening i]

end AlgebraicGeometry.RingedSpace.Hom

namespace AlgebraicGeometry.RingedSpace.Thickening.Hom

variable {T U : Thickening.{u}} [IsFirstOrderThickening T.hom] [IsFirstOrderThickening U.hom]

end AlgebraicGeometry.RingedSpace.Thickening.Hom
