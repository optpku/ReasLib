/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.Thickening.Hom
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Thickening
import StacksCheckRecall

@[expose] public section

open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.AlgebraicStack
open scoped Bicategory

universe u

/- Definition 106.3.1 (1): an algebraic stack `X'` is a thickening of an
algebraic stack `X` if `X` is a closed substack of `X'` and the associated
topological spaces are equal. -/

/- Definition 106.3.1 (2): a morphism of thickenings is a pair `(f, f')` with
`f' : X' ⟶ Y'` whose restriction to `X` factors through `Y`. -/

/- Definition 106.3.1 (3): thickenings over an algebraic stack `Z` and morphisms
of thickenings over `Z` equip the ambients with structure morphisms to `Z` so
that `f'` fits in a 2-commutative diagram. -/

