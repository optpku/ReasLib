/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import StacksCheckRecall.CommandCrossRef

public import ReasLib.CategoryTheory.Sites.Localization.Representable.LowerShriek
import StacksCheckRecall

@[expose] public section

/- Lemma 7.30.5 (0792): after identifying sheaves on `C / U` with objects over
`J.sheafifiedRepresentable U`, the forgetful functor is the localization lower shriek; its
comparison with `Over.star` is invertible. -/

