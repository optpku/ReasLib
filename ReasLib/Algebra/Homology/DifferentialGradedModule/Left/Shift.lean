/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DifferentialGradedModule.Opposite
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Shift.Category
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Shifts of Left Differential Graded Modules

The shift of a left DG module is transported through the equivalence with right modules over the
opposite DGA.  This makes the Koszul sign in the shifted left action canonical rather than a
second ad hoc action.  The explicit shift is promoted to a coherent categorical shift and to an
autoequivalence for every integer.
-/

@[expose] public section

noncomputable section

universe u v

open CategoryTheory
open scoped DifferentialGradedModule

namespace LeftDifferentialGradedModule

variable {R : Type u} [CommRing R]
variable {A : CochainDGAlgebra R}

namespace Shift

end Shift

end LeftDifferentialGradedModule
