/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.SpacesPullback
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.RepresentablePullback
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.SpacesTopos
import StacksCheckRecall

/-!
# Lemma 66.18.8

A morphism of algebraic spaces induces a morphism of étale sites of algebraic spaces,
hence a morphism of small étale topoi; if the morphism is representable this comes from
a morphism of small étale sites.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace

universe u

/- Lemma 66.18.8 (1): the continuous functor `V ↦ X ×_Y V` on étale sites of algebraic
spaces induces a morphism of sites `f_spaces,étale : X_spaces,étale ⟶ Y_spaces,étale`. -/

/- Lemma 66.18.8 (2): the rule `f ↦ f_spaces,étale` is compatible with composition. -/

/- Lemma 66.18.8 (3): transporting along Lemma 66.18.3 yields a morphism of topoi
`f_small : Sh(X_étale) ⟶ Sh(Y_étale)` compatible with composition. -/

/- Lemma 66.18.8 (4): if `f` is representable, then `f_small` comes from the morphism of
small étale sites given by `V ↦ X ×_Y V`. -/

