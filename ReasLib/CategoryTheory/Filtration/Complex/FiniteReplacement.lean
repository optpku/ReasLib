/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.Filtration.FilteredInjective
public import ReasLib.Algebra.Homology.CochainComplex.Filtration.StrictReplacement
public import ReasLib.CategoryTheory.Filtration.Complex.FiniteCategory
public import ReasLib.CategoryTheory.GradedObject.Homology
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Strict Filtered-Injective Replacements

This module states the reusable bounded-below replacement theorem for finite filtered complexes.
The finite-complex formulation is primary; the termwise-finite bridge retains the common input
shape used by filtered-complex applications.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe v u

namespace CategoryTheory

namespace FilteredComplex

variable {A : Type u} [Category.{v} A] [Abelian A] [EnoughInjectives A]

namespace StrictReplacement

end StrictReplacement

end FilteredComplex

end CategoryTheory
