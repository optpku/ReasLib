/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DifferentialGradedModule.DifferentialGraded
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Forget
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Graded
public import ReasLib.CategoryTheory.Homology.DegreewiseSplit.CochainHomology
public import ReasLib.CategoryTheory.ShortComplex.Admissible

/-!
# Admissible Differential Graded Module Morphisms

Admissibility for differential graded modules means splitness after forgetting the differential
but retaining the externally graded right action.  This file specializes the generic
functor-relative admissibility API to that faithful forgetful functor and constructs the
connecting DG-module morphism attached to an explicit graded splitting.
-/

@[expose] public section

noncomputable section

universe u v w

open CategoryTheory
open scoped DifferentialGradedModule

namespace DifferentialGradedModule

variable {R : Type u} [CommRing R]
variable {A : CochainDGAlgebra.{u, v} R}

namespace ShortComplex

end ShortComplex

namespace Graded.Hom

end Graded.Hom

namespace ShortComplex

end ShortComplex

end DifferentialGradedModule
