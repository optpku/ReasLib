/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Sites.Simplicial.SheafComparison
public import ReasLib.CategoryTheory.Sites.Grothendieck.SheafComparison
import StacksCheckRecall

@[expose] public section

open CategoryTheory Opposite

universe u v w

/- Lemma 85.3.4. Sheaves on the total site are equivalent to systems of stage sheaves
with compatible pushforward transitions. The covariant presentation is checked first. -/

/- Lemma 85.3.4. The fiberwise presentation gives the same description by stage topoi
and their morphisms. -/

