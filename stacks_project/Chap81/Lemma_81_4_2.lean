/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.Descent
import StacksCheckRecall

/-!
# Lemma 81.4.2

Descent of small étale sheaves along a morphism of algebraic spaces reduces to
the corresponding descent after étale base change to an étale covering of the
target, including pairwise fibre products.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace Limits

universe u

namespace AlgebraicGeometry.AlgebraicSpace.EtaleSheaf

/- Lemma 81.4.2: Let `S` be a scheme. Let `f : X ⟶ Y` be a morphism of algebraic
spaces over `S`. Let `{g i : Yᵢ i ⟶ Y}` be an étale covering of algebraic spaces.
If for each `i` the functor from sheaves on the small étale site of `Yᵢ i` to
descent data for étale sheaves with respect to `{Limits.pullback.snd f (g i)}`
is an equivalence, and for each `i, j` the corresponding functor for
`{Limits.pullback.snd f (Limits.pullback.fst (g i) (g j) ≫ g i)}` is an
equivalence, then the functor from sheaves on the small étale site of `Y` to
descent data for étale sheaves with respect to `{f}` is an equivalence. -/

end AlgebraicGeometry.AlgebraicSpace.EtaleSheaf
