/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.CategoryTheory.Sites.Topos.Retraction

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe w vC vD uC uD

/-!
# Lemma 34.12.2

The source applies a site-theoretic retraction to five named big scheme
topologies.  The reusable statement is independent of that finite list and is
owned by `ReasLib.CategoryTheory.Sites.Topos.Retraction`.
-/

/- Lemma 34.12.2: the continuous and cocontinuous morphisms of topoi induced by a fully faithful
functor of sites compose to the identity up to natural isomorphism on inverse images. -/

