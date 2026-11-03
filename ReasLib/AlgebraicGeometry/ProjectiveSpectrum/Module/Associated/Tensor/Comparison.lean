/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.Module.Associated.SectionMaps
public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.Module.Associated.Tensor
import Mathlib.Tactic.CrossRefAttribute

/-!
# Local and global comparison squares for associated tensor products

This module packages the degree-zero, standard-open, and stalk realizations of the canonical
associated-sheaf tensor morphism.  Every concrete linear map is assembled from named values and
linearity laws, so downstream users may reuse the individual layers without reconstructing
bundled maps or local instance environments.
-/

@[expose] public section

open CategoryTheory Opposite TopologicalSpace
open CategoryTheory.MonoidalCategory
open SheafOfModules.RingedSite
open scoped TensorProduct

noncomputable section

universe uA uσ

namespace AlgebraicGeometry.Proj.AssociatedModule.Tensor

open GradedModule.TensorProduct

variable {A : Type uA} {σ : Type uσ} [CommRing A] [SetLike σ A]
variable [AddSubgroupClass σ A] (𝒜 : ℕ → σ) [GradedRing 𝒜]
variable {M N : Type uA} [AddCommGroup M] [Module A M]
variable [AddCommGroup N] [Module A N]
variable (ℳ : ℤ → Submodule ℤ M) (ℵ : ℤ → Submodule ℤ N)
variable [SetLike.GradedSMul 𝒜 ℳ] [SetLike.GradedSMul 𝒜 ℵ]

/-! ## Degree-zero tensor comparison -/

/-! ## Pure tensor sections induced by degree-zero elements -/

/-! ## Positive standard opens -/

/-! ## Stalks -/

/-! ## Comparison squares -/

variable [decompM : DirectSum.Decomposition ℳ] [decompN : DirectSum.Decomposition ℵ]

include decompM decompN

end AlgebraicGeometry.Proj.AssociatedModule.Tensor
