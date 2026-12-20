/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.Algebra.Module.DifferentialOperator.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Scalar Extension of Linear Maps and Differential Operators

The lowest layer records only the commuting square for a linear map and its
scalar extension.  The differential-operator layer adds an order bound on top
of that relation, so either layer can be reused independently.
-/

@[expose] public section

universe u

open scoped TensorProduct

namespace LinearMap.BaseChange

section BaseChange

variable {R S S' M N : Type u}
variable [CommRing R] [CommRing S] [CommRing S']
variable [Algebra R S] [Algebra R S'] [Algebra S S']
variable [IsScalarTower R S S']
variable [AddCommGroup M] [Module S M] [Module R M] [IsScalarTower R S M]
variable [AddCommGroup N] [Module S N] [Module R N] [IsScalarTower R S N]

/-- An `R`-linear map on scalar-extended modules is an extension of `D` when the canonical
scalar-extension square commutes. -/
@[stacks 0H94]
def IsExtension (D : M →ₗ[R] N)
    (D' : S' ⊗[S] M →ₗ[R] S' ⊗[S] N) : Prop :=
  D'.comp ((TensorProduct.mk S S' M 1).restrictScalars R) =
      ((TensorProduct.mk S S' N 1).restrictScalars R).comp D

end BaseChange

section Composition

variable {R S S' M₁ M₂ M₃ : Type u}
variable [CommRing R] [CommRing S] [CommRing S']
variable [Algebra R S] [Algebra R S'] [Algebra S S']
variable [IsScalarTower R S S']
variable [AddCommGroup M₁] [Module S M₁] [Module R M₁] [IsScalarTower R S M₁]
variable [AddCommGroup M₂] [Module S M₂] [Module R M₂] [IsScalarTower R S M₂]
variable [AddCommGroup M₃] [Module S M₃] [Module R M₃] [IsScalarTower R S M₃]

namespace IsExtension

end IsExtension

end Composition

end LinearMap.BaseChange

namespace LinearMap.IsDifferentialOperatorOfOrder.BaseChange

section BaseChange

variable {R S S' M N : Type u}
variable [CommRing R] [CommRing S] [CommRing S']
variable [Algebra R S] [Algebra R S'] [Algebra S S']
variable [IsScalarTower R S S']
variable [AddCommGroup M] [Module S M] [Module R M] [IsScalarTower R S M]
variable [AddCommGroup N] [Module S N] [Module R N] [IsScalarTower R S N]

/-- An operator on scalar-extended modules is an extension of `D` of order `k` when the
scalar-extension square commutes and the target has the prescribed order bound. -/
@[stacks 0H94]
def IsExtension (D : M →ₗ[R] N) (k : ℕ)
    (D' : S' ⊗[S] M →ₗ[R] S' ⊗[S] N) : Prop :=
  LinearMap.BaseChange.IsExtension D D' ∧ D'.IsDifferentialOperatorOfOrder S' k

namespace IsExtension

end IsExtension

end BaseChange

section Composition

variable {R S S' M₁ M₂ M₃ : Type u}
variable [CommRing R] [CommRing S] [CommRing S']
variable [Algebra R S] [Algebra R S'] [Algebra S S']
variable [IsScalarTower R S S']
variable [AddCommGroup M₁] [Module S M₁] [Module R M₁] [IsScalarTower R S M₁]
variable [AddCommGroup M₂] [Module S M₂] [Module R M₂] [IsScalarTower R S M₂]
variable [AddCommGroup M₃] [Module S M₃] [Module R M₃] [IsScalarTower R S M₃]

namespace IsExtension

end IsExtension

end Composition

end LinearMap.IsDifferentialOperatorOfOrder.BaseChange
