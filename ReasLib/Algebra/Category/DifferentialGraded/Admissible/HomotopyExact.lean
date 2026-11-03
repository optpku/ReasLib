/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.DifferentialGraded.Admissible.Strictification
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Homotopy exactness of a graded split sequence

A map into the middle term which is null after the quotient, followed by a map which is null on
the subobject, has null-homotopic composite.
-/

open CategoryTheory

universe u v w

namespace CategoryTheory.ShortComplex.GradedSplitting

open DifferentialGradedCategory

variable {R : Type u} [CommRing R]
variable {A : Type v} [DifferentialGradedCategory.{u, v, w} R A]

end CategoryTheory.ShortComplex.GradedSplitting
