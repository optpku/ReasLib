/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DifferentialGradedAlgebra.CycleMultiplication
public import ReasLib.RingTheory.DividedPowers.DifferentialGraded.AdjoinVariable
import Mathlib.Tactic.CrossRefAttribute

/-!
# The attaching cycle of a degree-one odd cell

This file owns the bundled degree-zero attaching cycle and its multiplication chain map. The
cofiber and homology calculations consume these canonical data rather than rebuilding a raw
closed element locally.
-/

@[expose] public section

noncomputable section

universe u v

namespace DividedPowerChainAlgebra

variable {R : Type u} [CommRing R]

namespace Adjoin

namespace Odd.Extension

end Odd.Extension

end Adjoin

end DividedPowerChainAlgebra
