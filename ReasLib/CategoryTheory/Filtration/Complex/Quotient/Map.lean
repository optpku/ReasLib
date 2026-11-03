/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Filtration.Complex.Quotient
public import ReasLib.CategoryTheory.Filtration.Quotient.Map
public import ReasLib.CategoryTheory.Filtration.HomologicalComplex.Subquotient.Map
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Computation for filtered-complex quotients

This facade lifts the category-independent quotient and subquotient computations to cochain
complexes.  The map is kept as the canonical functorial map rather than a newly bundled wrapper.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe v u

namespace CategoryTheory.FilteredComplex

variable {A : Type u} [Category.{v} A] [Abelian A]
variable {K L : FilteredComplex A}

end CategoryTheory.FilteredComplex
