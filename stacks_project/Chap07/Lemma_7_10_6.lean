/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import StacksCheckRecall.CommandCrossRef
public import ReasLib.CategoryTheory.Sites.Sheafification.MatchingFamily

/-!
# Lemma 7.10.6

Matching-family refinement is owned by the generic concrete-sheafification
API. This chapter file retains only the labeled source-facing recall.
-/

@[expose] public section

/- Lemma 7.10.6 (00W7): after pulling back a matching family, its refinement
does not depend on the selected morphism into the pullback cover. -/

