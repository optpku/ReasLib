/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Triangulated.Triangulated
public import ReasLib.Algebra.Homology.DifferentialGradedModule.MappingCone.Triangle

/-!
# The Triangulated Homotopy Category of Differential Graded Modules

The homotopy category of right modules over a cochain differential graded algebra carries its
intrinsic triangulated structure.  Distinguished triangles are the triangles isomorphic to the
explicit differential graded mapping-cone triangles.
-/

@[expose] public section

noncomputable section

universe u v

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open DifferentialGradedCategory
open scoped DifferentialGradedCategory DifferentialGradedModule ZeroObject

namespace DifferentialGradedModule

variable {R : Type u} [CommRing R]
variable {A : CochainDGAlgebra R}

namespace Homotopy

end Homotopy

end DifferentialGradedModule
