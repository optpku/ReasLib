/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Module.Graded.Decomposition
public import ReasLib.Algebra.Module.Graded.LowerBound
public import ReasLib.Algebra.Module.Graded.Reindex
public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.GradedSections
public import ReasLib.CategoryTheory.Sites.Cohomology.Zero

/-!
# Degree-zero cohomology of graded twist families

For an arbitrary integer-indexed family of module sheaves on a projective spectrum, degree-zero
cohomology is transported from ordinary sections. Any graded action on those sections therefore
induces canonical actions on the cohomology degrees and all of their lower truncations.
-/

@[expose] public section

open CategoryTheory
open TopologicalSpace
open scoped AlgebraicGeometry DirectSum

noncomputable section

universe u v

namespace AlgebraicGeometry.Proj.GradedSections.Cohomology

variable {R : Type v} {A : Type u} [CommRing R] [CommRing A] [Algebra R A]
variable (𝒜 : ℕ → Submodule R A) [GradedAlgebra 𝒜]
variable (twist : ℤ → (Proj 𝒜).Modules)

section Graded

variable [DirectSum.Gmodule (fun m : ℕ ↦ 𝒜 m) (fun n : ℤ ↦ Γ(twist n, ⊤))]

end Graded

end AlgebraicGeometry.Proj.GradedSections.Cohomology
