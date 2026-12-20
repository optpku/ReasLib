/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Algebra.Module.DifferentialOperator.Basic
public import Mathlib.RingTheory.Kaehler.Basic
public import Mathlib.Tactic.CrossRefAttribute

/-!
# First-Order Differential Operators on an Algebra

This leaf packages the canonical decomposition of a first-order differential
operator from an algebra into an `S`-module.  The two components are its value
at `1` and the derivation obtained after removing multiplication by that value.
The construction is independent of principal-parts presentations.

@stack 09CM
-/

@[expose] public section

universe u v w w'

noncomputable section

open KaehlerDifferential

namespace DifferentialOperator.FirstOrder

section Decomposition

variable {R : Type u} {S : Type v} {N : Type w}
variable [CommRing R] [CommRing S] [Algebra R S]
variable [AddCommGroup N] [Module S N] [Module R N]
variable [IsScalarTower R S N]

/-- The multiplication operator `s ↦ s • x`, regarded as an `R`-linear map. -/
def multiplication (x : N) : S →ₗ[R] N :=
  LinearMap.smulRight (LinearMap.id : S →ₗ[R] S) x

/-- The `R`-linear map obtained by removing the value-at-one multiplication operator from `D`. -/
def derivationLinear (D : differentialOperatorsOrderLE R S S 1 N) : S →ₗ[R] N :=
  D.1 - multiplication (R := R) (S := S) (N := N) (D.1 1)

end Decomposition

section Naturality

variable {R : Type u} {S : Type v} {N : Type w} {N' : Type w'}
variable [CommRing R] [CommRing S] [Algebra R S]
variable [AddCommGroup N] [Module S N] [Module R N]
variable [IsScalarTower R S N]
variable [AddCommGroup N'] [Module S N'] [Module R N']
variable [IsScalarTower R S N']

end Naturality

end DifferentialOperator.FirstOrder
