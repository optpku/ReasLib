/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DifferentialGradedModule.Admissible.MappingConeComparison
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Triangulated

/-!
# Octahedra of Differential Graded Module Maps

Mapping-cone triangles give the canonical reusable TR4 presentation in the intrinsic DG
homotopy category.  For admissibly monic maps, companion statements identify all three cone
triangles with triangles associated to admissible short exact sequences.
-/

@[expose] public section

noncomputable section

universe u v

open CategoryTheory CategoryTheory.Pretriangulated CategoryTheory.Triangulated
open DifferentialGradedCategory
open scoped DifferentialGradedCategory DifferentialGradedModule

namespace DifferentialGradedModule.MappingCone

variable {R : Type u} [CommRing R]
variable {A : CochainDGAlgebra R}

end DifferentialGradedModule.MappingCone
