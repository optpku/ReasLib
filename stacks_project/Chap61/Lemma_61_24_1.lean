/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Proetale.Pushforward.Exact
import StacksCheckRecall

/-!
# Lemma 61.24.1

Exactness of the small pro-étale abelian direct image along a finite morphism
of schemes which is locally of finite presentation.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry AlgebraicGeometry.Scheme

universe u

namespace AlgebraicGeometry.Scheme.ProEt

/- Lemma 61.24.1: if `f : Z ⟶ X` is a finite morphism of schemes which is locally
of finite presentation, then
`smallPushforward f : Sheaf (topology Z) AddCommGrpCat ⥤ Sheaf (topology X) AddCommGrpCat`
is an exact functor. -/

end AlgebraicGeometry.Scheme.ProEt
