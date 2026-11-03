/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.FormallyUnramified
public import ReasLib.AlgebraicGeometry.Scheme.Module.Conormal
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Thickening.UniversalFirstOrder.Comparison
import StacksCheckRecall

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Thickening.IsUniversalFirstOrder

variable {X Y : Scheme.{u}} (g : X ⟶ Y)
  (T : Thickening.Over X) (U : Thickening.Over Y)
  [FormallyUnramified T.left.hom] [FormallyUnramified U.left.hom]
  [IsUniversalFirstOrder T] [IsUniversalFirstOrder U]
  (f : T.left.left ⟶ U.left.left) (sq : CommSq f T.left.hom U.left.hom g)

/- Lemma 37.7.5 (1): a commutative square of formally unramified morphisms canonically
extends to a morphism between their chosen universal first-order thickenings over `Y`. -/

/- Lemma 37.7.5 (2): the square induces the canonical pullback map from the conormal sheaf of
`U.left.hom` to that of `T.left.hom`. -/

end AlgebraicGeometry.Thickening.IsUniversalFirstOrder
