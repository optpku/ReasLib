/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.DifferentialGraded.Module.Derived.KInjective.RightDerived
import StacksCheckRecall

@[expose] public section

/-!
# Lemma 24.29.1

K-injective resolutions provide the reusable right-derived owner, its canonical functor and unit,
and the pointwise computation theorem.  The complete checks keep all site and target-category
assumptions visible without rebuilding local instances in this chapter file.
-/

open SheafOfModules.RingedSite.DifferentialGradedModule

