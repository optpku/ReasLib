/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Module.DifferentialOperator.FiniteOrder
public import ReasLib.Algebra.Module.DifferentialOperator.BaseChange
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Formally Étale Base Change of Differential Operators

@stack 0H94
@stack 0H95

The public statement in this leaf is independent of a chosen presentation of
principal parts. The corresponding principal-parts comparison is owned by a
separate leaf; consumers here only need the universal extension property.
-/

@[expose] public section

universe u

open scoped TensorProduct

namespace LinearMap.IsDifferentialOperatorOfOrder.BaseChange.FormallyEtale

section FormallyEtale

variable {R S S' M N : Type u}
variable [CommRing R] [CommRing S] [CommRing S']
variable [Algebra R S] [Algebra R S'] [Algebra S S']
variable [IsScalarTower R S S']
variable [AddCommGroup M] [Module S M] [Module R M] [IsScalarTower R S M]
variable [AddCommGroup N] [Module S N] [Module R N] [IsScalarTower R S N]

end FormallyEtale

end LinearMap.IsDifferentialOperatorOfOrder.BaseChange.FormallyEtale

namespace DifferentialOperator.FiniteOrderEndomorphisms

section FormallyEtale

variable {R S S' M : Type u}
variable [CommRing R] [CommRing S] [CommRing S']
variable [Algebra R S] [Algebra R S'] [Algebra S S']
variable [IsScalarTower R S S']
variable [AddCommGroup M] [Module S M] [Module R M] [IsScalarTower R S M]

namespace BaseChange

end BaseChange

namespace FormallyEtale

end FormallyEtale

end FormallyEtale

end DifferentialOperator.FiniteOrderEndomorphisms
