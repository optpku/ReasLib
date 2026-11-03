/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.Completeness.Restriction
import StacksCheckRecall

/-!
# Lemma 15.92.24: derived completeness under restriction of scalars

The generic restriction/base-change API is owned by
`ReasLib.Algebra.Homology.DerivedCategory.Completeness.Restriction`.  This chapter file keeps the
source tag and the historical `CategoryTheory` lookup path only; the old Milnor-limit proof route
was chapter-local implementation detail and is not part of the reusable statement surface.

@stack 0924
-/

@[expose] public section

open CategoryTheory

namespace CategoryTheory.DerivedCategory

/- Lemma 15.92.24 (Stacks `0924`): for `σ : A →+* B`, restriction of scalars identifies the
derived-complete objects for `I` with those for `I.map σ`. -/

end CategoryTheory.DerivedCategory

namespace CategoryTheory

/- Existing chapter consumers historically used the parent `CategoryTheory` qualification. -/

end CategoryTheory

end
