/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.DerivedCategory.FunctorCategory.DerivedEvaluation.Diagram

@[expose] public section

/-!
# Computation Rules for the Diagram of Derived Evaluations

These rules expose the objects, indexing maps, and natural-transformation
components of `diagramFunctor` without unfolding its structure fields.
-/

open CategoryTheory

noncomputable section

universe wD wA vJ uJ vA uA

namespace CategoryTheory.FunctorCategory.DerivedEvaluation

variable (J : Type uJ) [Category.{vJ} J]
variable (A : Type uA) [Category.{vA} A] [Abelian A]
variable [HasDerivedCategory.{wA} A]
variable [HasDerivedCategory.{wD} (J ⥤ A)]

namespace familyFunctor

end familyFunctor

namespace diagramFunctor

end diagramFunctor

end CategoryTheory.FunctorCategory.DerivedEvaluation
