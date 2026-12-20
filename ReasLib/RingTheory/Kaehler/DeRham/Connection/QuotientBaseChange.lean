/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.RingTheory.Kaehler.DeRham.Connection.BaseChange

/-!
# Base change for derivations into quotient differentials

If a map between two targets of Kähler differentials commutes with the canonical
base-change map on Kähler differentials, it also intertwines the derivations into
those targets. The compatibility follows by evaluating the square on the universal
differential of an element of the original algebra.
-/

@[expose] public section

open scoped TensorProduct
open CategoryTheory

universe u v

namespace Connection

variable {A : Type u} [CommRing A] {B : Type v} [CommRing B] [Algebra A B]
variable {A' : Type u} [CommRing A'] {B' : Type v} [CommRing B']
variable [Algebra A A'] [Algebra A' B'] [Algebra B B'] [Algebra A B']
variable [IsScalarTower A B B'] [IsScalarTower A A' B']
variable {Ω : Type v} [AddCommGroup Ω] [Module B Ω] [Module A Ω] [IsScalarTower A B Ω]
variable {Ω' : Type v} [AddCommGroup Ω'] [Module B' Ω'] [Module A' Ω']
variable [IsScalarTower A' B' Ω'] [Module B Ω'] [IsScalarTower B B' Ω']
variable {M : Type v} [AddCommGroup M] [Module B M]
variable [SMulCommClass A' B B']

/-- The commutative square of quotient differentials intertwines the induced
derivations. -/
theorem quotientDerivation_compatible
    (π : Ω[B⁄A] →ₗ[B] Ω) (π' : Ω[B'⁄A'] →ₗ[B'] Ω')
    (φ : Ω →ₗ[B] Ω')
    (hφ : π'.restrictScalars B ∘ₗ KaehlerDifferential.map A A' B B' =
      φ.restrictScalars B ∘ₗ π) (b : B) :
    φ ((π.compDer (KaehlerDifferential.D A B)) b) =
      (π'.compDer (KaehlerDifferential.D A' B')) (algebraMap B B' b) := by
  have h := LinearMap.congr_fun hφ (KaehlerDifferential.D A B b)
  change φ (π (KaehlerDifferential.D A B b)) =
    π' (KaehlerDifferential.D A' B' (algebraMap B B' b))
  simpa using h.symm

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
