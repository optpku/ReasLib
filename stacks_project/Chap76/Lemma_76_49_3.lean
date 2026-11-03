/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.ClosedImmersion.BaseLocus
import StacksCheckRecall

/-!
# Where a morphism of algebraic spaces is a closed immersion

In a commutative triangle of algebraic spaces `X ⟶ Y` over `Z` with
`X ⟶ Z` locally of finite type and universally closed, and with `Y ⟶ Z`
separated, a test map into `Z` factors through the closed-immersion base
locus if and only if the base-changed map `X_{Z'} ⟶ Y_{Z'}` is a closed
immersion.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicSpace CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.AlgebraicSpace.IsClosedImmersion

/- Lemma 76.49.3: Consider a commutative triangle of algebraic spaces over `S`
given by `f : X ⟶ Y` and `q : Y ⟶ Z`. Assume that `p = f ≫ q` is locally of
finite type and universally closed, and that `q` is separated. Then a
morphism `g : Z' ⟶ Z` factors through the open subspace
`baseLocus f q ⊂ Z` if and only if the base change
`Unramified.overBaseChange f q g : X_{Z'} ⟶ Y_{Z'}` is a closed immersion. -/

end AlgebraicGeometry.AlgebraicSpace.IsClosedImmersion
