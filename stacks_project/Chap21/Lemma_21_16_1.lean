/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Sites.Cech.Cofinal.FixedTargetFinite
import StacksCheckRecall

@[expose] public section

/-!
# Lemma 21.16.1

The finite cofinal covering system and its filtered-colimit cohomology comparison are owned by
`Sheaf.Cech.CofinalSystem.FiniteCoverings`.  This chapter file is the source-facing recall only;
downstream developments should import the ReasLib leaf directly.
-/

open CategoryTheory CategoryTheory.Limits Opposite

/- Lemma 21.16.1 (0739): a finite fixed-target cofinal Cech system gives a canonical filtered-
colimit comparison for objectwise sheaf cohomology. -/

#check @CategoryTheory.Sheaf.Cech.FixedTarget.FiniteCoverings
#check @CategoryTheory.Sheaf.Cech.FixedTarget.FiniteCoverings.members_mem

end
