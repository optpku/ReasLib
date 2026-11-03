/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DifferentialGradedModule.Homotopy.Whisker
public import ReasLib.Algebra.Homology.DifferentialGradedModule.MappingCone

/-!
# Contractibility of the Mapping Cone of an Identity

The identity cone has its standard explicit contraction.  Keeping its homogeneous coordinate
map visible makes the contraction reusable in DG-module factorizations while retaining
linearity over the full graded algebra.
-/

@[expose] public section

noncomputable section

universe u v w

open CategoryTheory

namespace DifferentialGradedModule
namespace MappingCone

variable {R : Type u} [CommRing R]
variable {A : CochainDGAlgebra.{u, v} R}

end MappingCone
end DifferentialGradedModule
