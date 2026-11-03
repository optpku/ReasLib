/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DifferentialGradedModule.Admissible
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Homotopy.Property

/-!
# Homotopy Exactness of Admissible DG-Module Rows

The reusable core only uses a chosen graded splitting of the middle row.  Admissibility supplies
that splitting choice-free, while the Stacks-facing theorem restores the three-row diagram and
all four endpoint-zero homotopy-commutativity assumptions.
-/

@[expose] public section

noncomputable section

universe u v w

open CategoryTheory

namespace DifferentialGradedModule
namespace ShortComplex

variable {R : Type u} [CommRing R]
variable {A : CochainDGAlgebra.{u, v} R}

end ShortComplex
end DifferentialGradedModule
