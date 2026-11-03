/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.DifferentialGraded.Functor.Triangulated
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Bimodule.Shift
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Shift.Category
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Triangulated

/-!
# Triangulated Tensoring by a Differential Graded Bimodule

The explicit shift comparison for relative tensor product supplies the global shift
compatibility instance for its functor on DG homotopy categories.  Triangulatedness then follows
from the generic theorem for DG functors.
-/

@[expose] public section

noncomputable section

universe u v w x y

open CategoryTheory
open DifferentialGradedCategory

namespace DifferentialGradedBimodule.Tensor

variable {R : Type u} [CommRing R]
variable {A : CochainDGAlgebra.{u, x} R} {B : CochainDGAlgebra.{u, y} R}

section

end

end DifferentialGradedBimodule.Tensor
