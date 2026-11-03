/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Sites.CategoryCohomology.Bar
public import ReasLib.CategoryTheory.Homology.CohomologicalDeltaFunctor.Effaceable
public import ReasLib.CategoryTheory.Homology.CohomologicalDeltaFunctor.ExactComplex
import Mathlib.Tactic.CrossRefAttribute

/-!
# The category-cohomology bar delta functor

The exact bar complex defines a cohomological delta functor in the coefficient presheaf.  Positive
degrees are effaceable, so this delta functor has the universal property used to compare it with
ordinary right-derived limits.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u v w

namespace CategoryTheory.CategoryCohomology.Bar

variable {C : Type u} [Category.{v} C]
variable [UnivLE.{max u v, w}]

end CategoryTheory.CategoryCohomology.Bar
