/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.Map.Basic
public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.Twist.BasicOpen

/-!
# Maps of the actual Serre twisting sheaves

The map is induced by sending a homogeneous fraction a/s to ψ(a)/ψ(s).
It acts on the locally representable point-families defining the associated
sheaf. No selected ProjTwistPresentation or arbitrary twist comparison is an
input. Full natural domain is used here; tensor-product base change has that
property, without a flatness or degree-one-generation hypothesis.
-/

@[expose] public section
open CategoryTheory AlgebraicGeometry Opposite
noncomputable section
universe u v w

namespace AlgebraicGeometry.Proj.AssociatedModule.GradedMap

variable {R : Type v} {R' : Type w} [CommRing R] [CommRing R']
variable {A B : Type (max u v w)} [CommRing A] [CommRing B]
variable [Algebra R A] [Algebra R' B]
variable {𝒜 : ℕ → Submodule R A} {ℬ : ℕ → Submodule R' B}
variable [GradedAlgebra 𝒜] [GradedAlgebra ℬ]

/-- The actual translated regular grading defining a Serre twist. -/
abbrev regularShift {R : Type v} [CommRing R] {A : Type u} [CommRing A] [Algebra R A]
    (𝒜 : ℕ → Submodule R A) (n : ℤ) :=
  GradedModule.shiftGrading (DirectSum.Decomposition.natToIntGrading 𝒜) n

/-- The full-domain scheme map, constructed from the standard-open localization maps. -/
def fullMap (ψ : 𝒜 →+*ᵍ ℬ) (hTop : projMapDomain ψ = ⊤) : Proj ℬ ⟶ Proj 𝒜 :=
  (Scheme.topIso (Proj ℬ)).inv ≫ ((Proj ℬ).isoOfEq hTop.symm).hom ≫ projMapMap ψ

end AlgebraicGeometry.Proj.AssociatedModule.GradedMap
