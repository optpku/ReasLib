/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Tensor
import StacksCheckRecall

@[expose] public section

/-!
# Definition 21.17.13: derived tensor core

The reusable construction is owned by `DerivedCategory.DerivedTensor`.  For module sheaves on a
ringed site, `SheafOfModules.RingedSite.moduleCategoryHasDerivedTensor` supplies the canonical
instance; this file only records the primitive source and derived-functor API used by the chapter.
-/

open CategoryTheory ComplexShape

/- Definition 21.17.13 (06YU): tensoring complexes of module sheaves has the canonical total
derived tensor construction. -/

end
