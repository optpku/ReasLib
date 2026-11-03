/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.DividedPowers.DifferentialGraded.BaseChange.Map.Surjective
public import ReasLib.RingTheory.DividedPowers.DifferentialGraded.Semilinear.RestrictScalars

/-!
# Base-change morphisms over the original base ring

Coefficient change between two explicit scalar-extension models is semilinear over the
coefficient algebra map.  Restricting both models to the original base ring turns it into an
ordinary divided-power chain-DGA morphism.  This is the form used by homology descent.
-/

@[expose] public section

noncomputable section

open scoped TensorProduct

universe uR uS uT uA

namespace DividedPowerChainAlgebra.BaseChange

variable {R : Type uR} {S : Type uS} {T : Type uT}
variable [CommRing R] [CommRing S] [CommRing T]
variable [Algebra R S] [Algebra R T]

end DividedPowerChainAlgebra.BaseChange
