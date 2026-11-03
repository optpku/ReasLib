/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.Monomorphism.Field
import StacksCheckRecall

/-!
# Monomorphisms into an fppf Spec(k)-cover of an algebraic stack

A monomorphism of algebraic stacks into a target that admits a locally finitely
presented, surjective, flat morphism from the spectrum of a field is either
empty or an equivalence.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open FiberedCategoryOver.Groupoids
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicStack

/- Lemma 100.11.4: Let `f : Z' ⟶ Z` be a monomorphism of algebraic stacks.
Assume there exists a field `k` and a locally finitely presented, surjective,
flat morphism `cover : GroupoidsOver.slice (Over.mk σ) ⟶ Z` from
`Spec (.of k)`. Then either `IsEmpty (Points Z')` or
`(toBasedFunctor f).IsEquivalence`. -/

/- A monomorphism of algebraic stacks into a target admitting a locally finitely
presented, surjective, flat morphism from `Spec (.of k)` is an equivalence if
and only if the source is nonempty. -/

end AlgebraicGeometry.AlgebraicStack
