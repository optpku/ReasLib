/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.Thickening.Hom

/-!
# Morphisms of thickenings of algebraic stacks

A morphism of thickenings is a pair of 1-morphisms together with a
2-isomorphism making the square with the two closed immersions 2-commute.
Over an algebraic stack `Z`, the ambient map is additionally a morphism over
`Z` via a 2-isomorphism in the triangle.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.AlgebraicStack
open scoped Bicategory

universe u

/- Definition 106.3.1 (2): a morphism of thickenings is a pair `(f, f')` with
`f' : X' ⟶ Y'` whose restriction to `X` factors through `Y`. -/

/- Definition 106.3.1 (3): thickenings over an algebraic stack `Z` and morphisms
of thickenings over `Z` equip the ambients with structure morphisms to `Z` so
that `f'` fits in a 2-commutative diagram. -/

