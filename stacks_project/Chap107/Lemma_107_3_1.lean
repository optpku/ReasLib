/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.AlgebraicStack.IrreducibleComponent.Map

@[expose] public section

open CategoryTheory AlgebraicGeometry TopologicalSpace
open scoped Bicategory

universe u

namespace AlgebraicGeometry.AlgebraicStack

/- Lemma 107.3.1 (1): if `f : U ⟶ X` is a smooth morphism from a scheme to a
locally Noetherian algebraic stack, then the closure of the image of any
irreducible component of `|U|` is an irreducible component of `|X|`. -/

/- Lemma 107.3.1 (2): if `f : U ⟶ X` is a surjective smooth morphism from a
scheme to a locally Noetherian algebraic stack, then every irreducible
component of `|X|` is the closure of the image of some irreducible component
of `|U|`. -/

/- If the image of an irreducible component of `U` under `mapOfSlice f` lands in
an irreducible component `T` of `|X|`, then the closure of that image equals
`T`. -/

end AlgebraicGeometry.AlgebraicStack
