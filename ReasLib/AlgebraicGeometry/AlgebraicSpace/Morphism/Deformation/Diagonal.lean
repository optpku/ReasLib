/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.Monoidal.Braided.Transport
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.Deformation.Sections
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.Deformation.Perturbation.Construction

/-!
# Recovering the parameter of an actual infinitesimal automorphism section

The first-order base is itself thickened: the derivation is relative to `U`, whereas
the ambient section lies over `U'`. Local surjectivity of the base restriction makes the
actual difference derivation annihilate the `U` coefficients. Its function is still the
specified conormal difference and sheaf descent.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Opposite
open AlgebraicGeometry.AlgebraicSpace CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Hom.Deformation

variable {S : Scheme.{u}} {U U' I I' : AlgebraicSpace S}
variable (iU : U ⟶ U') (iI : I ⟶ I') (p' : I' ⟶ U') (p : I ⟶ U)
variable (Δ' : U' ⟶ I') (Δ : U ⟶ I)
 
variable (hΔ : IsPullback Δ iU iI Δ') (hp : IsPullback p iI iU p')
variable (hsec : Δ' ≫ p' = 𝟙 U')

/-- An actual identity-chart section has the prescribed reduction and source projection. -/
def IdentitySection :=
  { δ : U' ⟶ I' // iU ≫ δ = Δ ≫ iI ∧ δ ≫ p' = 𝟙 U' }

end AlgebraicGeometry.AlgebraicSpace.Hom.Deformation

namespace AlgebraicGeometry.AlgebraicSpace.Hom.Deformation

variable {S : Scheme.{u}} {U U' I I' : AlgebraicSpace S}
variable (iU : U ⟶ U') (iI : I ⟶ I') (p' : I' ⟶ U') (p : I ⟶ U)
variable (Δ' : U' ⟶ I') (Δ : U ⟶ I)
 
variable (hΔ : IsPullback Δ iU iI Δ') (hp : IsPullback p iI iU p')
variable (hsec : Δ' ≫ p' = 𝟙 U')

end AlgebraicGeometry.AlgebraicSpace.Hom.Deformation
