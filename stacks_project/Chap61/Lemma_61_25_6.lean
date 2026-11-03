/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Proetale.Pushforward.Exact
import StacksCheckRecall

/-!
# Lemma 61.25.6

Exactness of the small pro-étale abelian direct image along a closed immersion
of schemes whose complement is a retrocompact open.
-/

public section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry AlgebraicGeometry.Scheme

universe u

namespace AlgebraicGeometry.Scheme.ProEt

/- Lemma 61.25.6: if `i : Z ⟶ X` is a closed immersion of schemes and
`(Set.range i)ᶜ` is a retrocompact open of `X`, then
`smallPushforward i` is an exact functor
`Sheaf (topology Z) AddCommGrpCat ⥤ Sheaf (topology X) AddCommGrpCat`. -/

end AlgebraicGeometry.Scheme.ProEt
