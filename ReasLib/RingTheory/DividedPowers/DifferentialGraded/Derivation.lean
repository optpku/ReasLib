/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DifferentialGradedAlgebra.Predifferential
public import ReasLib.RingTheory.DividedPowers.DifferentialGraded.ChainAlgebra

/-!
# Degree-two derivations of divided-power chain algebras

This file owns the divided-power refinement of a homogeneous derivation. In the homological
grading convention, the source's degree-two derivations lower degree by two, so their reusable
graded-algebra model has degree `-2`.
-/

@[expose] public section

noncomputable section

universe u v

open ChainGradedAlgebra

namespace DividedPowerChainAlgebra

variable {R : Type u} [CommRing R]

namespace PreservesDP

end PreservesDP

namespace DPDerivation

variable  {k : ℤ}

end DPDerivation

namespace DegreeTwoDerivation

end DegreeTwoDerivation

end DividedPowerChainAlgebra
