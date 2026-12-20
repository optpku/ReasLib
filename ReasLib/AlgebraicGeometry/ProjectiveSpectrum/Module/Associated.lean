/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.Stalk.Skyscraper
public import ReasLib.Algebra.Group.Action.NatInt
public import ReasLib.Algebra.Module.Graded.DegreeZero
public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.BasicOpen
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Definition
public import ReasLib.RingTheory.GradedAlgebra.HomogeneousLocalization.Module.Basic

/-!
# Sheaves associated to graded modules on projective spectra

This module constructs the module sheaf on a projective spectrum whose local sections are
locally represented by degree-zero homogeneous fractions.  Its standard-open sections, stalks,
and degree-zero global sections are related to the corresponding homogeneous localizations by
explicit canonical linear maps.
-/

@[expose] public section

open CategoryTheory Opposite TopologicalSpace

noncomputable section

universe u v w

namespace AlgebraicGeometry.Proj.AssociatedModule

variable {R : Type u} {A M : Type v} [CommRing R] [CommRing A] [Algebra R A]
variable [AddCommGroup M] [Module R M] [Module A M]
variable {σ : Type w} [SetLike σ A] [AddSubgroupClass σ A]
variable (𝒜 : ℕ → σ)
variable (ℳ : ℤ → Submodule R M)
variable [SetLike.GradedSMul 𝒜 ℳ]

/-- The nonnegative pieces of an integer-graded module. -/
abbrev nonnegativeGrading : ℕ → Submodule R M := fun n ↦ ℳ (n : ℤ)

variable [GradedRing 𝒜]

/-- The canonical ring map from the degree-zero ring to global functions on the projective
spectrum. -/
noncomputable def degreeZeroRingHom :
    𝒜 0 →+* (AlgebraicGeometry.Proj 𝒜).presheaf.obj (op ⊤) :=
  ((Scheme.ΓSpecIso (CommRingCat.of (𝒜 0))).inv ≫
    (AlgebraicGeometry.Proj.toSpecZero 𝒜).appTop).hom

end AlgebraicGeometry.Proj.AssociatedModule
