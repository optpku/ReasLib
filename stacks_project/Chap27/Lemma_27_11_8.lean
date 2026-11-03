/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import stacks_project.Chap27.Lemma_27_11_8_Veronese
public import stacks_project.Chap27.Lemma_27_8_7_AssociatedSheaf
public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.Module.Associated.Tensor
public import ReasLib.AlgebraicGeometry.Scheme.Module.Pullback.Monoidal
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

open AlgebraicGeometry
open CategoryTheory
open CategoryTheory.MonoidalCategory
open Opposite TopologicalSpace
open AlgebraicGeometry.Proj.AssociatedModule
open GradedModule.TensorProduct

universe u

namespace AlgebraicGeometry.Proj.Veronese

variable {A σ : Type u}
variable [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
variable (𝒜 : ℕ → σ) [GradedRing 𝒜]
variable (d : ℕ)

end AlgebraicGeometry.Proj.Veronese
