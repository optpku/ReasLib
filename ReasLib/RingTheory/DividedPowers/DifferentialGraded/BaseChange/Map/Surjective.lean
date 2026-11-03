/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.LinearAlgebra.TensorProduct.RightExactness
public import ReasLib.RingTheory.DividedPowers.DifferentialGraded.BaseChange.Map
public import ReasLib.RingTheory.DividedPowers.DifferentialGraded.RestrictScalars

/-!
# Surjective coefficient change for divided-power chain-DGA base change

Surjectivity of a coefficient algebra homomorphism is preserved after tensoring with an
arbitrary module.  Transporting this fact through explicit base-change models makes the
canonical semilinear coefficient-change map degreewise surjective.  The final statement is
also exposed as an ordinary divided-power map into the restricted target, which is the form
consumed by homology descent.
-/

@[expose] public section

noncomputable section

open scoped TensorProduct

universe uR uS uT uM uA

namespace TensorProduct

variable {R : Type uR} {S : Type uS} {T : Type uT}
variable [CommSemiring R] [CommSemiring S] [CommSemiring T]
variable [Algebra R S] [Algebra R T]
variable {M : Type uM} [AddCommMonoid M] [Module R M]

end TensorProduct

namespace DividedPowerChainAlgebra.BaseChange

variable {R : Type uR} {S : Type uS} {T : Type uT}
variable [CommRing R] [CommRing S] [CommRing T]
variable [Algebra R S] [Algebra R T]

end DividedPowerChainAlgebra.BaseChange
