/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Blowup.PointDomination
import StacksCheckRecall

/-!
# Domination of proper modifications by sequences of point blowups
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace

universe u

namespace AlgebraicGeometry.AlgebraicSpace

/- Lemma 89.4.4: Let `S` be a scheme. Let `X` be a Noetherian algebraic space over
`S`. Let `T ⊂ |X|` be a finite set of closed points `x` such that `X` is regular at
`x` and the local ring of `X` at `x` has dimension `2`. Let `f : Y ⟶ X` be a proper
morphism of algebraic spaces which is an isomorphism over `U = X \ T`. Then there
exists a sequence `X_n ⟶ ⋯ ⟶ X_0 = X` of blowups at closed points lying over `T`
and a factorization `X_n ⟶ Y ⟶ X` of the composition. -/

end AlgebraicGeometry.AlgebraicSpace
