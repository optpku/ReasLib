/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Kaehler.DeRham.Connection.Scalar
public import ReasLib.RingTheory.Kaehler.DeRham.Connection.QuotientBaseChange
public import ReasLib.LinearAlgebra.UniversallyInjective
public import Mathlib.Algebra.Homology.Homotopy

/-!
# Tools for split base change of connections

This module re-exports termwise scalar multiplication on the de Rham terms of a
connection and the compatibility of derivations into quotient differentials under
base change. It also re-exports universally injective linear maps and homotopies
of complexes.
-/

@[expose] public section

open CategoryTheory
open scoped TensorProduct

universe u v

namespace Connection

variable {A : Type u} [CommRing A] {B : Type v} [CommRing B] [Algebra A B]
variable {A' : Type u} [CommRing A'] {B' : Type v} [CommRing B']
variable [Algebra A A'] [Algebra A' B'] [Algebra B B'] [Algebra A B']
variable [IsScalarTower A B B'] [IsScalarTower A A' B'] [SMulCommClass A' B B']
variable {Ω : Type v} [AddCommGroup Ω] [Module B Ω] [Module A Ω] [IsScalarTower A B Ω]
variable {Ω' : Type v} [AddCommGroup Ω'] [Module B' Ω'] [Module A' Ω']
variable [IsScalarTower A' B' Ω'] [Module B Ω'] [IsScalarTower B B' Ω']
variable {M : Type v} [AddCommGroup M] [Module B M]

variable (π : Ω[B⁄A] →ₗ[B] Ω) (hπ : Function.Surjective π)
variable (δ : DifferentialOperator.DeRham.Family A B Ω[B⁄A])
variable (hδ : DifferentialOperator.DeRham.IsDifferential (KaehlerDifferential.D A B) δ)

variable (π' : Ω[B'⁄A'] →ₗ[B'] Ω') (hπ' : Function.Surjective π')
variable (δ' : DifferentialOperator.DeRham.Family A' B' Ω[B'⁄A'])
variable (hδ' : DifferentialOperator.DeRham.IsDifferential (KaehlerDifferential.D A' B') δ')

variable (φ : Ω →ₗ[B] Ω')
variable (hsquare : ∀ ω, φ (π ω) = π' (KaehlerDifferential.map A A' B B' ω))
variable (conn : Connection (π.compDer (KaehlerDifferential.D A B)) M)
variable (hconn : IsIntegrable conn C)

end Connection
