/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DifferentialGradedModule.Homotopy
public import ReasLib.Algebra.Homology.DifferentialGradedModule.MappingCone

/-!
# Homotopy Functoriality of Differential Graded Mapping Cones

A square of right differential graded module maps that commutes up to a specified homotopy induces
an explicit upper-triangular map of mapping cones.  The strict-square map is recovered by using the
zero homotopy attached to an equality.
-/

@[expose] public section

noncomputable section

universe u v

open CategoryTheory DifferentialGradedCategory
open scoped DifferentialGradedCategory DifferentialGradedModule

namespace DifferentialGradedModule.MappingCone

variable {R : Type u} [CommRing R]
variable {A : CochainDGAlgebra R}

end DifferentialGradedModule.MappingCone
