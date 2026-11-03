/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Whiskering
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.Algebra.Category.DifferentialGraded.Homotopy

/-!
# Functors out of a DG homotopy category

The quotient functor from closed degree-zero morphisms to DG homotopy classes is dense enough
to detect and construct natural transformations.  This leaf packages that universal-property
API independently of shifts, triangulations, and any particular differential graded category.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Functor

noncomputable section

universe u v w e z

namespace DifferentialGradedCategory.Comp.InK

variable {R : Type u} [CommRing R]
variable {C : Type v} [DifferentialGradedCategory.{u, v, w} R C]
variable {E : Type e} [Category.{z} E]

end DifferentialGradedCategory.Comp.InK
