/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.DividedPowers.DifferentialGraded.ChainAlgebra
public import ReasLib.RingTheory.DividedPowers.GradedAlgebra.Predifferential
public import ReasLib.Algebra.Homology.DifferentialGradedAlgebra.NonnegativeModel

/-!
# Chain divided-power algebras as divided-power predifferential algebras

A nonnegative chain divided-power algebra has an underlying divided-power graded algebra.  Its
differential restricts to the nonnegative pieces and extends by zero to the integer grading.  This
file packages that construction at the predifferential layer, where square-zero is a separate
property rather than part of the data.
-/

@[expose] public section

noncomputable section

universe u v

open ChainGradedAlgebra

namespace DividedPowerChainAlgebra

variable {R : Type u} [CommRing R]

end DividedPowerChainAlgebra
