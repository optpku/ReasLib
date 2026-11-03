/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DifferentialGradedModule.Admissible
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Homotopy

/-!
# Strictifying Homotopy-Commutative Squares of DG Modules

An admissibly monic top map lets one alter the right side of a homotopy-commutative square to
make it commute strictly.  Dually, an admissibly epic bottom map lets one alter the left side.
The construction-facing statements take the chosen homotopy explicitly; choice-free companions
consume only its existence.
-/

@[expose] public section

noncomputable section

universe u v w

open CategoryTheory

namespace DifferentialGradedModule

variable {R : Type u} [CommRing R]
variable {A : CochainDGAlgebra.{u, v} R}

end DifferentialGradedModule
