/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import ReasLib.CategoryTheory.DerivedCategory.Bounded.Sibling
import StacksCheckRecall

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe wA vA uA vD uD

namespace CategoryTheory.Functor

/- Lemma 57.10.2: exact triangulated functors `F, F' : DerivedCategory.Bounded A ⥤ D`
that are isomorphic after restriction along the heart inclusion
`i = DerivedCategory.Bounded.singleFunctor A 0`, and such that
`ShiftedHom (F.obj (i.obj X)) (F.obj (i.obj Y)) q` is a `Subsingleton` for all
objects `X, Y` of `A` and all `q < 0`, are siblings. -/

end CategoryTheory.Functor
