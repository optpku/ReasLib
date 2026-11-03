/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.MorphismProperty.SmoothLocal.Descent
import StacksCheckRecall

/-!
# Descent of smooth-local-on-source-and-target morphisms of algebraic stacks

If a morphism property of algebraic spaces is smooth local on the
source-and-target and fppf local on the target, then its lift to morphisms of
algebraic stacks descends along a surjective, flat, locally of finite
presentation base change.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open Bicategory
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicStack

/- Lemma 101.27.10: Let `P` be a property of morphisms of algebraic spaces
which is smooth local on the source-and-target and fppf local on the target.
Let `f : X ⟶ Y` be a morphism of algebraic stacks. Let `g : Z ⟶ Y` be a
surjective, flat, locally of finite presentation morphism of algebraic stacks.
If the base change `TwoFibreProduct.snd f g` has
`hasSmoothLocalAtSourceAndTarget P`, then `f` has
`hasSmoothLocalAtSourceAndTarget P`.

Stacks writes the base change as `Z ×_Y X ⟶ Z`; the Lean projection is
`TwoFibreProduct.snd f g`. -/

/- The lift of a morphism property of algebraic spaces that is smooth local on
the source-and-target and fppf local on the target descends along the second
projection of a bilimit `PseudoPullbackCone` against a surjective, flat,
locally of finite presentation morphism of algebraic stacks. -/

end AlgebraicGeometry.AlgebraicStack
