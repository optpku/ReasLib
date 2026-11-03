/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DifferentialGradedModule.Triangulated

/-!
# Mapping-Cone Triangles in the Triangulated DG Homotopy Category

This leaf records the reusable two-out-of-three API for the intrinsic mapping-cone triangles of
right differential graded modules.
-/

@[expose] public section

noncomputable section

universe u v

open CategoryTheory DifferentialGradedCategory

namespace DifferentialGradedModule.MappingCone

variable {R : Type u} [CommRing R]
variable {A : CochainDGAlgebra R}

end DifferentialGradedModule.MappingCone
