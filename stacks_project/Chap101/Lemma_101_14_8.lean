/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.UniversallyInjective.Descent
import StacksCheckRecall

/-!
# Descent of universally injective morphisms of algebraic stacks along fppf
algebraic-space coverings

Universal injectivity of a morphism of algebraic stacks follows from
universal injectivity of its base change along a surjective, flat, locally of
finite presentation morphism from an algebraic space.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open Bicategory
open scoped Bicategory

universe u

namespace AlgebraicGeometry.AlgebraicStack.UniversallyInjective

/- Lemma 101.14.8: Let `f : X ⟶ Y` be a morphism of algebraic stacks, and let
`g : W.toGroupoids ⟶ Y` be a `Groupoids.Hom.Surjective`, `Groupoids.Hom.Flat`,
and `Groupoids.Hom.LocallyOfFinitePresentation` morphism from an algebraic
space `W`. If the base change `TwoFibreProduct.snd f g` is universally
injective, then `f` is universally injective.

Stacks writes the base change as `W ×_Y X ⟶ W`; the Lean projection is
`TwoFibreProduct.snd f g`. -/

/- Universal injectivity of a morphism of algebraic stacks follows from
universal injectivity of the second projection of a bilimit
`PseudoPullbackCone` against a surjective, flat, locally of finite
presentation morphism from an algebraic space. -/

end AlgebraicGeometry.AlgebraicStack.UniversallyInjective
