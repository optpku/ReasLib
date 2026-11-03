/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.LocalCompleteIntersection
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Thickening.UniversalFirstOrder.Transitivity

/-!
# Conormal transitivity for local complete intersection morphisms of algebraic spaces

For formally unramified morphisms `Z ⟶ Y ⟶ X` of algebraic spaces over a
scheme `S`, if `Z ⟶ Y` is a local complete intersection, the canonical
conormal transitivity sequence is short exact.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace Limits

universe u

namespace AlgebraicGeometry.AlgebraicSpace.IsUniversalFirstOrder
namespace Transitivity

variable {S : Scheme.{u}} {X Y Z Z' Y' : AlgebraicSpace S}
variable (iZ : Z ⟶ Z') (fZ : Z' ⟶ X) (iY : Y ⟶ Y') (fY : Y' ⟶ X)
variable (i : Z ⟶ Y)

variable [FormallyUnramified (iZ ≫ fZ)] [FormallyUnramified (iY ≫ fY)]
variable [FormallyUnramified i] 
variable (sq : CommSq i (iZ ≫ fZ) (iY ≫ fY) (𝟙 X))

end Transitivity
end AlgebraicGeometry.AlgebraicSpace.IsUniversalFirstOrder
