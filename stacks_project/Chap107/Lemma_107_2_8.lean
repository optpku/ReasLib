/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.VersalRing.Smooth
import StacksCheckRecall

/-!
# Artin approximation of a versal ring by a smooth morphism

In Situation 107.2.1, if `A` is a versal ring at a finite-type field-valued
point and the stalk of `S` at the image of `Spec(k) ⟶ S` is a G-ring, then `A`
is realized as the completed stalk of a smooth finite-type 2-Yoneda chart.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry IsLocalRing
open FiberedCategoryOver.Groupoids
open GroupoidsOver
open scoped Bicategory

universe u

namespace AlgebraicGeometry.AlgebraicStack

/- Lemma 107.2.8: In Situation 107.2.1 let `x0 : Spec(k) ⟶ X` be a morphism
such that `Spec(k) ⟶ S` is of finite type with image `s`. Let `A` be a versal
ring to `X` at `x0`. If `O_{S,s}` is a G-ring, then there exist a smooth
morphism `U ⟶ X` whose source is a scheme and a point `u0 ∈ U` with residue
field `k` such that (1) `Spec(k) ⟶ U ⟶ X` coincides with `x0` and
(2) `O_{U,u0}^∧ ≅ A`. -/

end AlgebraicGeometry.AlgebraicStack
