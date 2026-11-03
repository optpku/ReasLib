/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Pullback
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Thickening.UniversalFirstOrder.Functorial

/-!
# Comparison pullbacks of universal first-order thickenings of algebraic spaces

Chosen universal first-order thickenings of `Z` and `Y` over `X` determine a
canonical comparison `Z' ⟶ Y'`. The fibre product `Y ×_{Y'} Z'`
carries a closed immersion of `Z` which is a universal first-order thickening
of `Z` over `Y`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace Limits

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.IsUniversalFirstOrder

variable {S : Scheme.{u}} {X Y Z Z' Y' : AlgebraicSpace S}
variable (iZ : Z ⟶ Z') (fZ : Z' ⟶ X) (iY : Y ⟶ Y') (fY : Y' ⟶ X)
variable (i : Z ⟶ Y)

variable [FormallyUnramified (iZ ≫ fZ)] [FormallyUnramified (iY ≫ fY)]
variable (sq : CommSq i (iZ ≫ fZ) (iY ≫ fY) (𝟙 X))

end AlgebraicGeometry.AlgebraicSpace.IsUniversalFirstOrder
