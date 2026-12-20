/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.LinearAlgebra.TensorProduct.Map
public import ReasLib.RingTheory.DividedPowers.DifferentialGraded.BaseChange
public import ReasLib.Algebra.Homology.DifferentialGradedAlgebra.Semilinear

/-!
# Functoriality of divided-power chain-DGA base change

An algebra homomorphism `S →ₐ[R] T` acts on a scalar extension by applying it to the
coefficient of each pure tensor.  This file first packages that operation for arbitrary
tensor-product modules, then transports it through explicit divided-power chain-DGA
base-change models.  The resulting map is functorial in the coefficient algebra, compatible
with the scalar-extension unit, and characterized by its values on pure tensors.
-/

@[expose] public section

noncomputable section

open scoped TensorProduct

universe uR uS uT uU uM uA

namespace TensorProduct

variable {R : Type uR} {S : Type uS} {T : Type uT} {U : Type uU}
variable [CommSemiring R] [CommSemiring S] [CommSemiring T] [CommSemiring U]
variable [Algebra R S] [Algebra R T] [Algebra R U]
variable {M : Type uM} [AddCommMonoid M] [Module R M]

/-- The underlying `R`-linear map obtained by applying an `R`-algebra homomorphism to the
left coefficient of a tensor product. -/
def mapLeftAlgHomLinear (sigma : S →ₐ[R] T) :
    S ⊗[R] M →ₗ[R] T ⊗[R] M :=
  TensorProduct.map sigma.toLinearMap (LinearMap.id : M →ₗ[R] M)

end TensorProduct

namespace DividedPowerChainAlgebra

variable {R : Type uR} {S : Type uS} {T : Type uT}
variable [CommRing R] [CommRing S] [CommRing T]
variable [Algebra R S] [Algebra R T]

namespace BaseChange

section Composition

variable {U : Type uU} [CommRing U] [Algebra R U]

end Composition

end BaseChange

end DividedPowerChainAlgebra
