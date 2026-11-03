/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Preadditive
public import ReasLib.CategoryTheory.GradedObject.Instances

/-!
# Underlying Graded Modules of Differential Graded Modules

This file owns the external, degree-indexed category of right graded modules over a cochain
differential graded algebra.  Unlike `GradedModule.Right`, this presentation does not first form
the direct sum of the homogeneous pieces.  It is therefore the canonical target for forgetting
the differential of the external presentation `DifferentialGradedModule`.

For admissibility, retaining the graded right action is essential: a splitting in this category
is a graded `A`-module splitting, not merely a degreewise `R`-linear splitting.
-/

@[expose] public section

noncomputable section

universe u v w

open CategoryTheory

namespace DifferentialGradedModule

variable {R : Type u} [CommRing R]

namespace Graded

variable {A : CochainDGAlgebra.{u, v} R}

end Graded

end DifferentialGradedModule
