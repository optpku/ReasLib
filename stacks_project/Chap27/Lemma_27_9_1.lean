/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.Module.Associated.Tensor.Comparison
import Mathlib.Tactic.CrossRefAttribute
import StacksCheckRecall

@[expose] public section

open CategoryTheory Opposite TopologicalSpace
open CategoryTheory.MonoidalCategory
open SheafOfModules.RingedSite

noncomputable section

universe uA uσ

namespace AlgebraicGeometry

open Proj.AssociatedModule
open GradedModule.TensorProduct

variable {A : Type uA} {σ : Type uσ} [CommRing A] [SetLike σ A]
variable [AddSubgroupClass σ A] (𝒜 : ℕ → σ) [GradedRing 𝒜]
variable {M N : Type uA} [AddCommGroup M] [Module A M]
variable [AddCommGroup N] [Module A N]
variable (ℳ : ℤ → Submodule ℤ M) (ℵ : ℤ → Submodule ℤ N)
variable [SetLike.GradedSMul 𝒜 ℳ] [SetLike.GradedSMul 𝒜 ℵ]
variable [DirectSum.Decomposition ℳ] [DirectSum.Decomposition ℵ]

/- Lemma 27.9.1 (1): the canonical morphism from the tensor product of two associated
graded-module sheaves on `Proj 𝒜` to the sheaf associated to their graded tensor product. -/

variable {d : ℕ} (f : 𝒜 d) (hd : 0 < d)

/- Lemma 27.9.1 (2): on every positive standard open, the canonical sheaf morphism agrees with
the tensor comparison on degree-zero homogeneous localizations. -/

variable (x : Proj 𝒜)

/- Lemma 27.9.1 (3): on every stalk, the canonical sheaf morphism agrees with the tensor
comparison at the corresponding homogeneous prime. -/

/- Lemma 27.9.1 (4): the degree-zero global-section square for the canonical tensor morphism
commutes. -/

end AlgebraicGeometry
