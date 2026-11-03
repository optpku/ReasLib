/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.CategoryTheory.Action.SmallBoundClosed

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits

variable {G : Type u} [Group G]

/- Lemma 3.10.2. The small full category of `G`-sets supplied by the preceding lemma
contains the left-regular action, has countable products and coproducts and all fibre
products and pushouts agreeing with the ambient category, and contains every stable
subset of a member up to isomorphism. The full preceding hypothesis is retained as
`Action.IsSmallBoundClosed P`. -/
@[stacks 000V] #check (Action.IsSmallBoundClosed.contains_leftRegular :
  ∀ {P : ObjectProperty (Action (Type u) G)}, Action.IsSmallBoundClosed P →
    P (Action.leftRegular G))

/- Discrete countable diagrams give products and coproducts, including finite and empty
families. Walking cospans give fibre products, and walking spans give pushouts.
The canonical comparison morphisms express agreement with the ambient constructions. -/

