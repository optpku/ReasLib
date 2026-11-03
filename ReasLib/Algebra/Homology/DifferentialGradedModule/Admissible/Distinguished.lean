/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DifferentialGradedModule.Admissible.Triangle
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Triangulated

/-!
# Distinguished Triangles from Admissible DG-Module Sequences

The intrinsic triangulated structure is canonically owned by mapping-cone triangles.  This leaf
relates that owner to the textbook presentation by admissible short exact sequences, without
introducing a second distinguished-triangle family.
-/

@[expose] public section

noncomputable section

universe u v w

open CategoryTheory CategoryTheory.Pretriangulated DifferentialGradedCategory
open scoped DifferentialGradedCategory DifferentialGradedModule

namespace DifferentialGradedModule.ShortComplex

variable {R : Type u} [CommRing R]
variable {A : CochainDGAlgebra.{u, v} R}

end DifferentialGradedModule.ShortComplex

namespace DifferentialGradedModule.Homotopy

variable {R : Type u} [CommRing R]
variable {A : CochainDGAlgebra.{u, v} R}

end DifferentialGradedModule.Homotopy
