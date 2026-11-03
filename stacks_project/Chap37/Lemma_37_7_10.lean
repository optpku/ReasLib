/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Thickening.UniversalFirstOrder.ConormalSequence
import StacksCheckRecall

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Thickening.IsUniversalFirstOrder.Differentials

variable {X S : Scheme.{u}} (T : Thickening.Over X) (f : X ⟶ S)
  [FormallyUnramified T.left.hom] [IsUniversalFirstOrder T]

/- Lemma 37.7.10: if `T` is a universal first-order thickening of a formally
unramified morphism `T.left.hom : Z ⟶ X` over `S`, then the canonical sequence
`C_{Z/X} ⟶ T.left.hom^* Ω_{X/S} ⟶ Ω_{Z/S} ⟶ 0` is exact, and its first arrow is
induced by `d_{Z'/S}`. -/

end AlgebraicGeometry.Thickening.IsUniversalFirstOrder.Differentials
