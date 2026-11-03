/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DifferentialGradedModule.MappingCone
import StacksCheckRecall

@[expose] public section

open CategoryTheory

universe u v w

namespace DifferentialGradedModule

variable {R : Type u} [CommRing R]
variable {A : CochainDGAlgebra.{u, w} R}

/- Definition 22.6.1 (09KA): the cone of `f : K ⟶ L` is the right differential graded
`A`-module with degree-`n` term `L.X n × K.X (n + 1)` and differential
`(d_L, f; 0, -d_K)`. -/

/- The canonical map `i : L ⟶ mappingCone f` is the inclusion of the first summand. -/

/- The canonical map `p : mappingCone f ⟶ K[1]` is the projection to the shifted source. -/

/- The underlying complex agrees canonically with Mathlib's mapping-cone construction. -/

end DifferentialGradedModule
