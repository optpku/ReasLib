/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import ReasLib.CategoryTheory.Sites.Over.Topos.Composition
import ReasLib.AlgebraicGeometry.Scheme.Sites.H.Presentation
import StacksCheckRecall

@[expose] public section

open CategoryTheory
open scoped MorphismOfTopoiIn

universe u v



/- Lemma 38.34.19: the morphisms of topoi induced on the big h sites satisfy
`g_big ∘ f_big = (g ∘ f)_big`. -/

