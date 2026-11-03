/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Chow.Noetherian
import StacksCheckRecall

/-!
# Chow embeddings over a Noetherian algebraic space

A separated finite-type morphism of algebraic spaces into a Noetherian algebraic
space admits a dense open on the source that, after a `U`-admissible blowup,
opens into a proper representable space obtained by blowing up a closed subspace
of a relative projective space.
-/

@[expose]
public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

/- Lemma 76.40.3: Let `S` be a scheme. Let `f : X ⟶ Y` be a morphism of
algebraic spaces over `S`. Assume `f` is separated and of finite type, and
`Y` is Noetherian. Then there exists a dense open subspace `U ⊂ X` and a
commutative diagram in which the arrows with source `U.X` are open immersions,
`X' ⟶ X` is a `U`-admissible blowup, `X' ⟶ Z'` is an open immersion, and
`Z' ⟶ Y` is a proper representable morphism of algebraic spaces. More
precisely, `Z' ⟶ Z` is a `U`-admissible blowup and
`Z ⟶ ProjectiveSpace n Y` is a closed immersion. -/

end AlgebraicGeometry.AlgebraicSpace
