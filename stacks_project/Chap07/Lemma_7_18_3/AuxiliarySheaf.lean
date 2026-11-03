/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import StacksCheckRecall.CommandCrossRef
public import ReasLib.CategoryTheory.Sites.Cofiltered.ColimitSection

/-!
# Auxiliary quotient sections

The reusable quotient construction formerly implemented in this supporting
chapter file is owned by
`CategoryTheory.CofilteredSiteDiagram.ColimitSection`.  It presents sections
of a colimit-site sheaf by stage representatives, common lowering, and a
quotient; downstream files should import that ReasLib leaf directly.
-/

@[expose] public section

namespace CategoryTheory.CofilteredSiteDiagram

/- Lemma 7.18.3 (0A35): the auxiliary quotient construction used in the
filtered-colimit argument is available as a reusable colimit-site section
API. -/

end CategoryTheory.CofilteredSiteDiagram
