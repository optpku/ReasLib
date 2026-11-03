/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Abelian.Projective.Ext
import StacksCheckRecall

@[expose] public section

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Abelian.Ext CategoryTheory.Limits

universe w v u

variable {C : Type u} [Category.{v} C] [Abelian C]
variable (P : C)

/- Lemma 12.28.2 (1) ↔ (2) [013C]: projectivity is detected by exactness of the preadditive
co-Yoneda functor. -/

/- Lemma 12.28.2 (1) ↔ (3) [013C]: projectivity is detected by splitting every short exact
sequence ending at the object. -/

section

variable [HasExt.{w} C]

/- Lemma 12.28.2 (1) ↔ (4) [013C]: projectivity is detected by vanishing of all degree-one
extensions out of the object. -/

/- Lemma 12.28.2 [013C]: the source's four equivalent characterizations. -/

end
