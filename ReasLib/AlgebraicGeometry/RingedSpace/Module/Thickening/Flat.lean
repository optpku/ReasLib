/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.IdealMul.Comparison
public import ReasLib.AlgebraicGeometry.RingedSpace.Morphism.Thickening.Strict
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.FlatOver

/-!
# Flatness of modules along a strict morphism of first-order thickenings

For a strict morphism of first-order thickenings, an `𝒪_{X'}`-module whose restriction
to `X` is flat over `S` is flat over `S'` if and only if the canonical map
`f^* 𝒥 ⊗ F ⟶ ℐ F'` is an isomorphism, in which case both factor maps are isomorphisms.
-/

@[expose] public section

open CategoryTheory CategoryTheory.MonoidalCategory
open AlgebraicGeometry.RingedSpace
open AlgebraicGeometry.RingedSpace (Modules)
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.Thickening.Hom

variable {T U : Thickening.{u}} [IsFirstOrderThickening T.hom] [IsFirstOrderThickening U.hom]
variable (g : T ⟶ U) (F' : T.right.Modules)

end AlgebraicGeometry.RingedSpace.Thickening.Hom
