/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.Morphism.QuasiCompact.Descent
import StacksCheckRecall

/-!
# Descent of quasi-compact morphisms of algebraic stacks along fppf morphisms

Quasi-compactness of a morphism of algebraic stacks follows from
quasi-compactness of its base change along a surjective, flat, locally of
finite presentation morphism of algebraic stacks.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open Bicategory
open scoped Bicategory

universe u

namespace AlgebraicGeometry.AlgebraicStack.QuasiCompact

/- Lemma 101.27.16: Let `f : X ⟶ Y` be a morphism of algebraic stacks. Let
`g : Z ⟶ Y` be a surjective, flat, locally of finite presentation morphism of
algebraic stacks. If the base change `TwoFibreProduct.snd f g` is quasi-compact,
then `f` is quasi-compact. -/

/- Quasi-compactness of a morphism of algebraic stacks follows from
quasi-compactness of the second projection of a bilimit `PseudoPullbackCone`
against a surjective, flat, locally of finite presentation morphism of
algebraic stacks. -/

end AlgebraicGeometry.AlgebraicStack.QuasiCompact
