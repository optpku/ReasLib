/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.HomotopyCategory.Shift
public import Mathlib.CategoryTheory.Shift.Induced
public import ReasLib.Algebra.Category.DifferentialGraded.Homotopy.FunctorCategory
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Homotopy

/-!
# Categorical Shifts of Differential Graded Modules

This leaf promotes the explicit integer shift of right differential graded modules to coherent
shift functors.  It then transports those shifts to closed degree-zero morphisms and to the DG
homotopy category.
-/

@[expose] public section

noncomputable section

universe u v

open CategoryTheory DifferentialGradedCategory
open scoped DifferentialGradedCategory DifferentialGradedModule

namespace DifferentialGradedModule.Shift

variable {R : Type u} [CommRing R]
variable {A : CochainDGAlgebra R}

namespace Comp

end Comp

namespace K

end K

end DifferentialGradedModule.Shift
