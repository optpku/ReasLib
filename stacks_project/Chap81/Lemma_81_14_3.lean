/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.Proper.Blowup
import StacksCheckRecall

/-!
# Isomorphisms near a closed subset after admissible blowups

A proper morphism of qcqs algebraic spaces that is an isomorphism near a
closed subset of a quasi-compact open has, after a `V`-admissible blowup, a
strict transform that is an isomorphism near the closure of that subset.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.AlgebraicSpace

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

/- Lemma 81.14.3. Let `S` be a scheme. Let `f : X ⟶ Y` be a proper morphism of
quasi-compact and quasi-separated algebraic spaces over `S`. Let `V ⊂ Y` be a
quasi-compact open and `U = f⁻¹(V)`. Let `T ⊂ |V|` be a closed subset such that
`f|_U : U ⟶ V` is an isomorphism over an open neighbourhood of `T` in `V`. Then
there exists a `V`-admissible blowing up `Y' ⟶ Y` such that the strict transform
`f' : X' ⟶ Y'` of `f` is an isomorphism over an open neighbourhood of the
closure of `T` in `|Y'|`. -/

end AlgebraicGeometry.AlgebraicSpace
