/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.Birational.DenseOpen
import StacksCheckRecall

/-!
# Dense open restrictions of birational morphisms of algebraic spaces

A birational morphism of decent algebraic spaces with finitely many
irreducible components becomes an isomorphism between dense opens after
restriction, provided it is locally of finite type with reduced target, or
locally of finite presentation.
-/

@[expose]
public section

open CategoryTheory AlgebraicGeometry

universe u

open AlgebraicGeometry.AlgebraicSpace

/- Lemma 68.22.4: Let `S` be a scheme. Let `f : X ⟶ Y` be a birational morphism
of algebraic spaces over `S` which are decent and have finitely many
irreducible components. Assume either `f` is locally of finite type and `Y` is
reduced, or `f` is locally of finite presentation. Then there exist dense opens
`U ⊂ X` and `V ⊂ Y` such that `f(U) ⊂ V` and `f|_U : U ⟶ V` is an
isomorphism. -/

/- A birational morphism that is locally of finite type onto a reduced target
restricts to an isomorphism between dense opens. -/

/- A birational morphism that is locally of finite presentation restricts to
an isomorphism between dense opens. -/

