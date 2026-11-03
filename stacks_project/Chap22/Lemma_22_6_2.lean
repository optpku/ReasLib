/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DifferentialGradedModule.MappingCone.Triangle
import StacksCheckRecall

@[expose] public section

universe u v w

open CategoryTheory
open scoped DifferentialGradedModule

namespace DifferentialGradedModule.MappingCone

variable {R : Type u} [CommRing R]
variable {A : CochainDGAlgebra.{u, w} R}

/- Lemma 22.6.2 (09KD): a square of right differential graded `A`-module maps that commutes
up to the specified homotopy `H` induces a morphism between its mapping-cone triangles in
`K(Mod(A, d))`. -/

/- Its third component is represented by the explicit upper-triangular cone map
`(b, H; 0, a)`. -/

end DifferentialGradedModule.MappingCone
