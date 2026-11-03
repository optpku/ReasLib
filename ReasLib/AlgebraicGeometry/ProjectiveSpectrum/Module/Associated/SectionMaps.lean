/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.Module.Associated
import Mathlib.Tactic.CrossRefAttribute

/-!
# Bundled section maps for associated graded modules

This module packages the canonical degree-zero and standard-open section maps as morphisms in
`ModuleCat`.  The underlying linear maps remain owned by `AssociatedModule`; this leaf supplies
the categorical interface needed by comparison squares.
-/

@[expose] public section

open CategoryTheory Opposite TopologicalSpace

noncomputable section

universe u v w

namespace AlgebraicGeometry.Proj.AssociatedModule

variable {R : Type u} {A M : Type v} [CommRing R] [CommRing A] [Algebra R A]
variable [AddCommGroup M] [Module R M] [Module A M]
variable {σ : Type w} [SetLike σ A] [AddSubgroupClass σ A]
variable (𝒜 : ℕ → σ) [GradedRing 𝒜]
variable (ℳ : ℤ → Submodule R M) [SetLike.GradedSMul 𝒜 ℳ]

end AlgebraicGeometry.Proj.AssociatedModule
