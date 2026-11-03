/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.Versality
import StacksCheckRecall

/-!
# Versality at a finite type point versus smoothness of an open restriction

In Situation 107.2.1, versality of `x` at a finite type point `u0` is equivalent
to smoothness of `hat x`, versality of the associated formal object, and
smoothness of `x` after restriction to some open neighbourhood of `u0`. In that
case the completed stalk is a versal ring at the induced field-valued point.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open FiberedCategoryOver.Groupoids
open scoped Bicategory

noncomputable section

universe u

open GroupoidsOver

namespace AlgebraicGeometry.AlgebraicStack

/- Lemma 107.2.6 (1): In Situation 107.2.1 let `x : U ⟶ X` be a morphism where
`U` is a scheme locally of finite type over `S`. Let `u0 ∈ U` be a finite type
point. Set `k = κ(u0)` and denote `x0 : Spec(k) ⟶ X` the induced map. The
following are equivalent: `x` is versal at `u0`; `hat x : F_{U, k, u0} ⟶
F_{X, k, x0}` is smooth; the formal object associated to `x` restricted to
`Spec(O_{U, u0}^∧)` is versal; and there is an open neighbourhood `U' ⊆ U` of
`u0` such that `x|_{U'} : U' ⟶ X` is smooth. -/

end AlgebraicGeometry.AlgebraicStack
