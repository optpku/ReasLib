/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.PointLike.Decent

/-!
# Point-like decent algebraic spaces

A decent algebraic space admitting a surjective étale morphism from the spectrum of a
field is isomorphic to the spectrum of a finite separable subextension.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace AlgebraicGeometry.AlgebraicSpace

/- Lemma 68.12.8: Let `S` be a scheme, `k` a field, and `X` a decent algebraic space
over `S`. If there is a surjective étale morphism `Spec(k) ⟶ X`, then `X` is isomorphic
over `S` to `Spec(k')` for a finite separable extension `k / k'`. -/

end AlgebraicGeometry.AlgebraicSpace
