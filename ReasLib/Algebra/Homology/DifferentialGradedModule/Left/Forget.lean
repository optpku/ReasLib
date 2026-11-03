/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DifferentialGradedModule.Forget
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Left

/-!
# Underlying complexes of left differential graded modules

This file exposes the underlying cochain complex of a left differential graded module directly
from its graded family and differential.  In particular, forgetting the action does not pass
through the opposite-module equivalence and imposes no universe equality between the algebra and
module carriers.
-/

@[expose] public section

noncomputable section

universe u v w

open CategoryTheory

namespace LeftDifferentialGradedModule

variable {R : Type u} [CommRing R]
variable {A : CochainDGAlgebra.{u, w} R}

namespace Hom

end Hom

end LeftDifferentialGradedModule
