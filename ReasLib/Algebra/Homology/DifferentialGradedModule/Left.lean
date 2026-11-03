/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DifferentialGradedModule.Module

/-!
# Left Differential Graded Modules

This leaf owns left modules over a cochain differential graded algebra and their ordinary
category.  The conversion to right modules over the opposite algebra lives in the separate
`Opposite` leaf.
-/

@[expose] public section

noncomputable section

universe u v w

open CategoryTheory

variable {R : Type u} [CommRing R]

namespace LeftDifferentialGradedModule

end LeftDifferentialGradedModule

namespace LeftDifferentialGradedModule

variable {A : CochainDGAlgebra R}

namespace Hom

end Hom

end LeftDifferentialGradedModule
