/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Module.Graded.TensorProduct.NatInt
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Tensor.Bilinear
public import ReasLib.AlgebraicGeometry.Scheme.Module.Monoidal
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Stalk.Tensor
public import ReasLib.RingTheory.Localization.TensorProduct
public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.Module.Associated
import Mathlib.Tactic.CrossRefAttribute

/-!
# Tensor products and associated sheaves on `Proj`

This module brings together the total-degree grading on tensor products of integer-graded
modules and the construction of their associated sheaves on the projective spectrum.
It also imports tensor products of module sheaves, their stalk comparisons, and the
compatibility of localization with tensor products.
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

variable [decompM : DirectSum.Decomposition ℳ] [decompN : DirectSum.Decomposition ℵ]

include decompM decompN

end AlgebraicGeometry.Proj.AssociatedModule.Tensor
