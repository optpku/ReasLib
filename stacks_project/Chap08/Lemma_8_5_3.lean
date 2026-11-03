/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Stack.StronglyCartesianSubcategory
import StacksCheckRecall

@[expose] public section

namespace CategoryTheory

/- Lemma 8.5.3: if `p : S ⥤ C` is a stack over `(C, J)`, then its restriction to the
strongly cartesian morphisms is a stack in groupoids over `(C, J)`. -/

/- The stack part and the canonical groupoid-fibered projection are independently reusable. The
following `map` API is only the object-and-`1`-morphism action; arbitrary vertical `2`-morphisms do
not necessarily restrict to the strongly-cartesian subcategories. -/

end CategoryTheory
