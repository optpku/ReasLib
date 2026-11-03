/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.FullSubcategory.Stack
import StacksCheckRecall

@[expose] public section

/-!
# Full subcategories of stacks

The proof-only descent transport and cartesian-lift scaffolding for this item is owned by
`ReasLib.CategoryTheory.Fibered.FullSubcategory.Stack`.  The chapter entry is a direct recall of
that criterion, with the source's fiberwise hypotheses represented by
`ObjectProperty.IsStableUnder.CartesianPullback` and the choice-independent
`ObjectProperty.Fiberwise.IsLocal` API.
-/

namespace CategoryTheory

/- Lemma 8.4.3 (tag 04TU): a full subcategory of a stack remains a stack when its defining
property is stable under fiberwise cartesian pullback up to isomorphism and its fiberwise
iso-closure is local for the covering topology. -/

#check @ObjectProperty.fiber
#check @ObjectProperty.IsStableUnder.CartesianPullback

#check @ObjectProperty.Fiberwise.IsLocal

#check @ObjectProperty.IsFiberwiseLocal

/- The reusable fiber comparison keeps both functors and the identity-owner unit and counit
explicit; later proofs need not transport an equivalence along functor equalities. -/

end CategoryTheory
