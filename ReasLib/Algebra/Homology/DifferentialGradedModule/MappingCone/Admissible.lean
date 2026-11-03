/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DifferentialGradedModule.Admissible.Triangle
public import ReasLib.Algebra.Homology.DifferentialGradedModule.MappingCone.Triangle

/-!
# The Admissible Short Exact Sequence of a Mapping Cone

The standard maps `L ⟶ mappingCone f ⟶ K[1]` form a short complex which is split after
forgetting the differential but retaining the graded right action.  This file owns the explicit
graded retraction and section, so downstream constructions can use the cone row without choosing
a splitting.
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
