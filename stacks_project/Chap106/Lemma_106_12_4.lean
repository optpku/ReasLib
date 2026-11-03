/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.Moduli
import StacksCheckRecall

/-!
# Affine-flat recognition of uniform categorical moduli spaces

A morphism from an algebraic stack to an algebraic space is a uniform
categorical moduli space as soon as every base change along a flat morphism
from an affine scheme is a categorical moduli space.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicStack

/- Lemma 106.12.4. Let `f : X ⟶ Y.toGroupoids` be a morphism from an algebraic
stack to an algebraic space. If for every affine scheme `Y'` and every flat
morphism `g : AlgebraicSpace.ofOver Y' ⟶ Y` the base change
`pullbackSnd f g` is a categorical moduli space, then `f` is a uniform
categorical moduli space. -/

/- A morphism from an algebraic stack to an algebraic space is a uniform
categorical moduli space if and only if every base change along a flat morphism
from an affine scheme is a categorical moduli space. -/

end AlgebraicGeometry.AlgebraicStack
