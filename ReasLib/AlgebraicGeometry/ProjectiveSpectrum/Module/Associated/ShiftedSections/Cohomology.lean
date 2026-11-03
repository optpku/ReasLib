/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.GradedSections.Cohomology
public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.Module.Associated.ShiftedSections
import Mathlib.Tactic.CrossRefAttribute

/-!
# Degree-zero cohomology of shifted associated sheaves

This module specializes the generic cohomology API for a graded family of associated sheaves
obtained by shifting an internally graded module. The generic instances remain the unique
owners of the transported graded and truncated module structures.
-/

@[expose] public section

open CategoryTheory
open TopologicalSpace
open scoped AlgebraicGeometry DirectSum

noncomputable section

universe u

namespace AlgebraicGeometry.Proj.AssociatedModule.ShiftedSections.Cohomology

variable {A M : Type u} [CommRing A] [AddCommGroup M] [Module A M]
variable (𝒜 : ℕ → Submodule ℤ A) [GradedAlgebra 𝒜]
variable (ℳ : ℤ → Submodule ℤ M) [SetLike.GradedSMul 𝒜 ℳ]
variable [DirectSum.Decomposition ℳ]

end AlgebraicGeometry.Proj.AssociatedModule.ShiftedSections.Cohomology
