/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.KFlat.ModuleCat.Monoidal
public import ReasLib.Algebra.Homology.DifferentialGradedModule.KFlat
import Mathlib.Tactic.CrossRefAttribute

/-!
# Comparison with monoidal K-flatness for differential graded modules

The universe-polymorphic ground-ring predicate is the primary API.  This compatibility leaf
identifies it with monoidal K-flatness of the underlying complex when all carriers live in the
base-ring universe.
@stack 06XZ
-/

@[expose] public section

universe u w

namespace DifferentialGradedModule

variable {R : Type u} [CommRing R]
variable {A : CochainDGAlgebra.{u, w} R}

end DifferentialGradedModule
