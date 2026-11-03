/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Sites.Family.Localization.Injective
import StacksCheckRecall

/-!
# Lemma 85.15.4

Localization inverse image along `forget K` preserves injective abelian sheaves
and K-injective complexes of abelian sheaves.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits ComplexShape

universe w u v

namespace CategoryTheory.SemiRepresentableFamily

variable {C : Type u} [Category.{v} C]

/- Lemma 85.15.4 (1): for `K` in `SR(C)`, inverse image along
`forget K : OverSite K ⥤ C` sends injective abelian sheaves to injective abelian sheaves. -/

/- Lemma 85.15.4 (2): for `K` in `SR(C)`, inverse image along
`forget K : OverSite K ⥤ C` sends K-injective complexes of abelian sheaves to
K-injective complexes of abelian sheaves. -/

end CategoryTheory.SemiRepresentableFamily
