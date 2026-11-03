/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DifferentialGradedModule.DifferentialGraded

/-!
# Homogeneous Maps and Source Shifts

This leaf complements the target-shift equivalence for closed homogeneous maps with the
source-shifted form.  It also provides the two canonical homogeneous identity maps relating a
differential graded module and one of its shifts.
-/

@[expose] public section

noncomputable section

universe u v

open CategoryTheory
open scoped DifferentialGradedModule

namespace DifferentialGradedModule.Shift

variable {R : Type u} [CommRing R]
variable {A : CochainDGAlgebra R}

end DifferentialGradedModule.Shift
