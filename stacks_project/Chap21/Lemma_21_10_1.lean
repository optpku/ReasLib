/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Sites.AbelianSheaf.Injective
import StacksCheckRecall

@[expose] public section

open CategoryTheory

/- Lemma 21.10.1 (Tag 03F6): an injective abelian sheaf remains injective after
forgetting to the category of abelian presheaves.  The reusable owner is the
`PreservesInjectiveObjects` instance for `sheafToPresheaf`. -/

/- Lemma 21.10.1 (Tag 03F6), objectwise form. -/

/- The objectwise statement is the specialization of the generic functor API. -/
#check @CategoryTheory.Functor.injective_obj_of_injective
