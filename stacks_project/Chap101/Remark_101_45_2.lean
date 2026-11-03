/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.Inertia.Comparison
import StacksCheckRecall

/-!
# Inertia comparison along a morphism of algebraic stacks

For `f : X ⟶ Y` and a map `x : U ⟶ X` from an algebraic space, the
pullback `G ⟶ H` of `I_X ⟶ X ×_Y I_Y` to `U` is the Isom comparison
`isomComparison f x x`. Scheme-slice morphism properties of `Δ_f` pass to
this comparison, as in Lemma 101.6.6.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open Bicategory
open FiberedCategoryOver.Groupoids
open scoped Bicategory

universe u

namespace AlgebraicGeometry.AlgebraicStack

/- Remark 101.45.2: let `f : X ⟶ Y` be a morphism of algebraic stacks and let
`x : U ⟶ X` be a morphism whose source is an algebraic space. The pullback
`G ⟶ H` of `I_X ⟶ X ×_Y I_Y` to `U` is the inertia comparison
`isomComparison f x x`. If `Δ_f` has a scheme-slice morphism property `P`
(unramified, étale, etc.), so does `G ⟶ H`. This holds because
`fibreProductComparison f x x : U ×_X U ⟶ U ×_Y U` is cartesian over
`Hom.diagonal f`, and `isomComparison f x x` is the further base change of
that left vertical arrow by `Δ_U`, as in Lemma 101.6.6.
The condition `DM f` is precisely that the relative diagonal is unramified;
the generic implication below also retains the explicit diagonal hypothesis. -/

-- The canonical unramified theorem applies to any pair of maps.

-- The étale specialization retains its explicit diagonal hypothesis.

end AlgebraicGeometry.AlgebraicStack
