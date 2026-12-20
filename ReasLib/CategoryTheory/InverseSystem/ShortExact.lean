/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import ReasLib.CategoryTheory.ShortComplex.FunctorCategory
public import ReasLib.CategoryTheory.InverseSystem.Sequential

/-!
# Exactness of Inverse Systems

Exactness and short exactness of inverse-system rows are detected by evaluation at every stage.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe v u

namespace CategoryTheory.SequentialInverseSystem.ShortComplex

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- Evaluate a sequential inverse-system short complex at the natural-number stage `i`. -/
abbrev app (S : CategoryTheory.ShortComplex (SequentialInverseSystem C)) (i : ℕ) :
    CategoryTheory.ShortComplex C :=
  CategoryTheory.ShortComplex.FunctorCategory.app S (op i)

namespace ShortExact

end ShortExact

end CategoryTheory.SequentialInverseSystem.ShortComplex
