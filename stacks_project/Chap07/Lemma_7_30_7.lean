/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import StacksCheckRecall.CommandCrossRef

public import ReasLib.CategoryTheory.Sites.Localization.Representable.Relocalization
import StacksCheckRecall

@[expose] public section

/- 04IS (Lemma 7.30.7): this is exactly the canonical mate comparison
`RepresentableLocalization.relocalizationInverseImageOverPullback J f` and its `IsIso` theorem
from Lemma 7.25.9. -/

