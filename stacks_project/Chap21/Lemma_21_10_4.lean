/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Sites.Cech.Injectivity
import StacksCheckRecall

@[expose] public section

open CategoryTheory CategoryTheory.Limits

/- Lemma 21.10.4 (Tag 0A6G): for a covering family, the normalized degree-one Čech-to-site
cohomology comparison is injective, hence a monomorphism. -/

