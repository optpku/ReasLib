/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.Additive
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Module

/-!
# Linear Structure on Differential Graded Modules

This leaf equips right differential graded modules over a fixed cochain differential graded
algebra with their canonical preadditive and linear category structures.  The operations are
computed degreewise on the underlying linear maps.
-/

@[expose] public section

noncomputable section

universe u v

open CategoryTheory

namespace DifferentialGradedModule

variable {R : Type u} [CommRing R]
variable {A : CochainDGAlgebra R}

end DifferentialGradedModule
