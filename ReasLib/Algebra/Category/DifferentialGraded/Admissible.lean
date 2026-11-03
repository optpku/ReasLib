/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.DifferentialGraded.Homotopy.Equivalence
public import ReasLib.CategoryTheory.ShortComplex.Admissible
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Admissibility in a differential graded category

Admissibility is splitness after forgetting the differential but retaining every degree-zero
morphism.  This file supplies the intrinsic `Comp` predicates and morphism properties used by
the abstract cone and triangulation APIs.
-/

open CategoryTheory

universe u v w

namespace DifferentialGradedCategory
namespace Comp

variable {R : Type u} [CommRing R]
variable {A : Type v} [DifferentialGradedCategory.{u, v, w} R A]

end Comp
end DifferentialGradedCategory

namespace CategoryTheory.ShortComplex

open DifferentialGradedCategory

variable {R : Type u} [CommRing R]
variable {A : Type v} [DifferentialGradedCategory.{u, v, w} R A]

end CategoryTheory.ShortComplex

open DifferentialGradedCategory
