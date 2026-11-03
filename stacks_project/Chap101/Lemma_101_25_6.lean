/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.Flat.Valuation
import StacksCheckRecall

/-!
# Lifting valuation rings through flat morphisms of algebraic stacks

A flat morphism of algebraic stacks lifts a valuation-ring point of the target
after an extension of valuation rings, provided the closed point of the source
spectrum lands in the image of the map on points.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicStack

/- Lemma 101.25.6: Let `f : X ⟶ Y` be a flat morphism of algebraic stacks.
Let `Spec(A) ⟶ Y` be a morphism where `A` is a valuation ring. If the closed
point of `Spec(A)` maps to a point of `|Y|` in the image of `|X| ⟶ |Y|`, then
there exists a 2-commutative diagram `Spec(A') ⟶ X` over `Spec(A) ⟶ Y` where
`A → A'` is an extension of valuation rings in the sense of
`IsExtensionOfValuationRings` (More on Algebra, Definition 15.124.1). -/

end AlgebraicGeometry.AlgebraicStack
