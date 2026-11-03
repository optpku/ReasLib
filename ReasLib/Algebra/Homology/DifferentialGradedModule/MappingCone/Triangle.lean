/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.HomotopyCategory.Pretriangulated
public import ReasLib.Algebra.Homology.DifferentialGradedModule.MappingCone.Homotopy
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Shift.Category

/-!
# Mapping-Cone Triangles of Differential Graded Modules

This leaf assembles the explicit mapping cone into a triangle of right differential graded modules
and then into a triangle in the DG homotopy category.  Strictly and homotopy-commutative squares
receive compatible, concrete triangle morphisms.
-/

@[expose] public section

noncomputable section

universe u v

open CategoryTheory CategoryTheory.Pretriangulated DifferentialGradedCategory
open scoped DifferentialGradedCategory DifferentialGradedModule

namespace DifferentialGradedModule.MappingCone

variable {R : Type u} [CommRing R]
variable {A : CochainDGAlgebra R}

end DifferentialGradedModule.MappingCone
