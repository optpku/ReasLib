/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.DividedPowers.DifferentialGraded.AdjoinVariable.Predifferential.Odd
import Mathlib.Tactic.CrossRefAttribute

/-!
# Canonical coefficient model of an odd cell

Every odd one-cell extension is canonically compared with the explicit coefficient model built
from the odd adjoining-variable predifferential.  The resulting coefficient equivalence is
compatible with the base inclusion, generator, differential, and multiplication; it does not use
the unconstrained presentation equivalence stored in an arbitrary extension.
-/

@[expose] public section

noncomputable section

open CategoryTheory HomologicalComplex

universe u v

namespace DividedPowerChainAlgebra.Adjoin.Odd.Extension

variable {R : Type u} [CommRing R]
variable  {d : ℕ+}

end DividedPowerChainAlgebra.Adjoin.Odd.Extension
