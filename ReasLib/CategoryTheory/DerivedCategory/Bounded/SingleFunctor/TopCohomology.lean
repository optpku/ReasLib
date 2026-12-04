/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.DerivedCategory.Bounded.SingleFunctor.Homology

/-!
# Cohomology of single objects in derived categories

This module re-exports the single-object and cohomology APIs for boundedness variants of the
derived category. In the bounded-below derived category, taking degree-`n` cohomology of
an object placed in degree `n` recovers the original object, naturally in that object.
-/

@[expose] public section

universe w v u

namespace CategoryTheory.DerivedCategory.Bounded

end CategoryTheory.DerivedCategory.Bounded
