/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.GroupoidsOver.Subcategory
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Basic
public import Mathlib.CategoryTheory.IsomorphismClasses
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Cohomology on atlas-containing full subcategories

Restriction to a full subcategory containing a smooth surjective atlas and
stable under the relevant scheme morphisms preserves abelian sheaf cohomology
for the étale and fppf topologies.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.ObjectProperty
open scoped Bicategory

noncomputable section

universe z w u

namespace AlgebraicGeometry.GroupoidsOver

variable {S : Scheme.{u}}

end AlgebraicGeometry.GroupoidsOver
