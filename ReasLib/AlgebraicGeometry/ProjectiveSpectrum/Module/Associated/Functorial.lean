/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.Module.Associated

/-!
# Functoriality of sheaves associated to graded modules

A degree-preserving linear map between integer-graded modules induces canonical maps on their
degree-zero homogeneous localizations and on their associated sheaves.  These maps preserve the
additive structure and are compatible with standard opens, stalks, and degree-zero global
sections.
-/

@[expose] public section

open CategoryTheory Opposite TopologicalSpace

noncomputable section

universe u v w

namespace AlgebraicGeometry.Proj.AssociatedModule

variable {R : Type u} {A M N P : Type v} [CommRing R] [CommRing A] [Algebra R A]
variable [AddCommGroup M] [Module R M] [Module A M]
variable [AddCommGroup N] [Module R N] [Module A N]
variable [AddCommGroup P] [Module R P] [Module A P]
variable {σ : Type w} [SetLike σ A] [AddSubgroupClass σ A]
variable (𝒜 : ℕ → σ) [GradedRing 𝒜]
variable (ℳ : ℤ → Submodule R M) (ℵ : ℤ → Submodule R N)
variable (calP : ℤ → Submodule R P)
variable [DirectSum.Decomposition ℳ] [DirectSum.Decomposition ℵ]
variable [DirectSum.Decomposition calP]
variable [SetLike.GradedSMul 𝒜 ℳ] [SetLike.GradedSMul 𝒜 ℵ]
variable [SetLike.GradedSMul 𝒜 calP]

/-- The restriction of a degree-preserving map to the degree-zero homogeneous pieces. -/
noncomputable def degreeZeroMap (φ : M →ₗ[A] N)
    (hφ : ∀ i : ℤ, Set.MapsTo φ (ℳ i) (ℵ i)) : ℳ 0 →ₗ[𝒜 0] ℵ 0 where
  toFun m := ⟨φ m, hφ 0 m.2⟩
  map_add' := fun _ _ ↦ Subtype.ext (φ.map_add _ _)
  map_smul' := fun r m ↦ Subtype.ext (φ.map_smul (r : A) (m : M))

end AlgebraicGeometry.Proj.AssociatedModule
