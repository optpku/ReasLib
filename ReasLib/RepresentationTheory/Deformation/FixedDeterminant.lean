/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.RepresentationTheory.Deformation.Local

/-!
# Deformations with fixed determinant

A fixed determinant is specified by a continuous character to the units of the
`ℓ`-adic integers that reduces to the determinant of the residual representation.
A deformation over a local coefficient algebra must have the determinant obtained
by extending that character along the coefficient map.

The universal property requires that every deformation over a complete local
test algebra with the same specified character arise, up to conjugacy, by
extension of scalars along a unique local algebra homomorphism.
-/

@[expose] public section

noncomputable section

open Matrix Matrix.GeneralLinearGroup IsLocalRing

universe u v w

namespace Deformation

/-- The coefficient character reduces to the determinant of the residual representation. -/
def LiftsResidualDeterminant {ℓ : ℕ} [Fact ℓ.Prime] {n : Type v} {G : Type w}
    [DecidableEq n] [Fintype n] [Group G] [TopologicalSpace G]
    (ρ₀ : G →ₜ* GL n (ZMod ℓ)) (δ : G →ₜ* ℤ_[ℓ]ˣ) : Prop :=
  (Units.map PadicInt.toZMod.toMonoidHom).comp δ.toMonoidHom =
    GeneralLinearGroup.det.comp ρ₀.toMonoidHom

/-- A representation has the chosen determinant after extending coefficients. -/
def HasFixedDeterminant {ℓ : ℕ} [Fact ℓ.Prime] {n : Type v} {G : Type w} {R : Type u}
    [DecidableEq n] [Fintype n] [Group G] [TopologicalSpace G]
    [CommRing R] [Algebra ℤ_[ℓ] R] [TopologicalSpace R]
    (δ : G →ₜ* ℤ_[ℓ]ˣ) (ρ : G →ₜ* GL n R) : Prop :=
  ∀ g : G, (ρ g).det = Units.map (algebraMap ℤ_[ℓ] R).toMonoidHom (δ g)

/-- A residual lift has the prescribed determinant and reduces to the residual representation. -/
def IsFixedDeterminantDeformation {ℓ : ℕ} [Fact ℓ.Prime]
    {n : Type v} {G : Type w} {R : Type u}
    [DecidableEq n] [Fintype n] [Group G] [TopologicalSpace G]
    [CommRing R] [IsLocalRing R] [Algebra ℤ_[ℓ] R]
    [TopologicalSpace R] [IsTopologicalRing R]
    [Fact (IsAdic (maximalIdeal R))] [IsLAdicAlgebra ℓ R]
    (ρ₀ : G →ₜ* GL n (ZMod ℓ)) (δ : G →ₜ* ℤ_[ℓ]ˣ)
    (ρ : G →ₜ* GL n R) : Prop :=
  LiftsResidualDeterminant ρ₀ δ ∧ IsDeformation ρ₀ ρ ∧ HasFixedDeterminant δ ρ

/-- Universality among complete local deformations with one fixed determinant, using the same determinant in every test algebra. -/
def IsUniversalFixedDeterminantDeformation {ℓ : ℕ} [Fact ℓ.Prime]
    {n : Type v} {G : Type w} {R : Type u}
    [DecidableEq n] [Fintype n] [Group G] [TopologicalSpace G]
    [CommRing R] [IsLocalRing R] [Algebra ℤ_[ℓ] R]
    [TopologicalSpace R] [IsTopologicalRing R]
    [Fact (IsAdic (maximalIdeal R))]
    [IsAdicComplete (maximalIdeal R) R] [IsLAdicAlgebra ℓ R]
    (ρ₀ : G →ₜ* GL n (ZMod ℓ)) (δ : G →ₜ* ℤ_[ℓ]ˣ)
    (ρuniv : G →ₜ* GL n R) : Prop :=
  IsFixedDeterminantDeformation ρ₀ δ ρuniv ∧
    ∀ (S : Type u) [CommRing S] [IsLocalRing S] [Algebra ℤ_[ℓ] S]
      [TopologicalSpace S] [IsTopologicalRing S]
      [Fact (IsAdic (maximalIdeal S))]
      [IsAdicComplete (maximalIdeal S) S] [IsLAdicAlgebra ℓ S]
      (σ : G →ₜ* GL n S),
      IsFixedDeterminantDeformation ρ₀ δ σ →
        ∃! ψ : R →ₐ[ℤ_[ℓ]] S,
          IsLocalHom ψ.toRingHom ∧
            IsConjugate ((GeneralLinearGroup.map ψ.toRingHom).comp ρuniv.toMonoidHom)
              σ.toMonoidHom

end Deformation
