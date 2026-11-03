/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import ReasLib.AlgebraicGeometry.AlgebraicStack.UniversalHomeomorphism.Descent
import StacksCheckRecall

/-!
# Descent of universal homeomorphisms of algebraic stacks along fppf
algebraic-space coverings

A morphism of algebraic stacks is a universal homeomorphism if its base change
along a surjective, flat, locally of finite presentation morphism from an
algebraic space is a universal homeomorphism.
-/

open CategoryTheory AlgebraicGeometry
open Bicategory
open scoped Bicategory

universe u

/- Lemma 101.15.5: Let `f : X ⟶ Y` be a morphism of algebraic stacks, and let
`g : W.toGroupoids ⟶ Y` be a `Groupoids.Hom.Surjective`, `Groupoids.Hom.Flat`,
and `Groupoids.Hom.LocallyOfFinitePresentation` morphism from an algebraic
space `W`. If the base change `TwoFibreProduct.snd f g` is a universal
homeomorphism, then `f` is a universal homeomorphism.

Stacks writes the base change as `W ×_Y X ⟶ W`; the Lean projection is
`TwoFibreProduct.snd f g`. -/

/- A morphism of algebraic stacks is a universal homeomorphism if the second
projection of a bilimit `PseudoPullbackCone` against a surjective, flat,
locally of finite presentation morphism from an algebraic space is a
universal homeomorphism. -/

