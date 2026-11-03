/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.CoherentCohomology
public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.GradedSections.Cohomology
public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.Module.Associated.EventualSections
public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.Module.Associated.ShiftComparison
public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.Module.Associated.ShiftedSections.Cohomology
public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.Module.Associated.TwistedSections.Cohomology
public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.Twist.RatioOpen
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Cohomology.Map
public import ReasLib.CategoryTheory.Sites.Cohomology.Zero
public import ReasLib.RingTheory.GradedAlgebra.PositiveGenerators
import Mathlib.Tactic.CrossRefAttribute

/-!
# Finite sections of associated module sheaves

This module relates the homogeneous pieces of an internally graded module to degree-zero
cohomology of its shifted associated sheaves. It also records the canonical maps between
truncated tensor-twist and shifted-associated-sheaf sections.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open TopologicalSpace
open scoped AlgebraicGeometry DirectSum

noncomputable section

universe u

namespace AlgebraicGeometry

variable {A M : Type u} [CommRing A] [AddCommGroup M] [Module A M]
variable (𝒜 : ℕ → Submodule ℤ A) [GradedAlgebra 𝒜]
variable (ℳ : ℤ → Submodule ℤ M) [SetLike.GradedSMul 𝒜 ℳ]

namespace Proj.AssociatedModule.Presentation

variable {𝒜}
variable {Mpiece : ℤ → Type u} [∀ n : ℤ, AddCommGroup (Mpiece n)]

end Proj.AssociatedModule.Presentation

namespace Proj.AssociatedModule.ShiftComparison.Truncated

end Proj.AssociatedModule.ShiftComparison.Truncated

namespace Proj.AssociatedModule.ShiftedSections.Truncated

end Proj.AssociatedModule.ShiftedSections.Truncated

namespace Proj.AssociatedModule.ShiftComparison.CohomologyZero

end Proj.AssociatedModule.ShiftComparison.CohomologyZero

namespace Proj.AssociatedModule.FiniteSections

end Proj.AssociatedModule.FiniteSections

end AlgebraicGeometry
