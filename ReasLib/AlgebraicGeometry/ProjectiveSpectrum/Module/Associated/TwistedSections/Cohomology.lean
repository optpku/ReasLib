/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.GradedSections.Cohomology
public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.Module.Associated.TwistedSections

/-!
# Degree-zero cohomology of associated twisted sections

Degree-zero cohomology of the tensor twists is transported from ordinary twisted global
sections. The resulting graded module restricts canonically to every lower-bounded family,
whose direct sum is then a module over the ambient graded algebra.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.MonoidalCategory
open TopologicalSpace
open scoped AlgebraicGeometry DirectSum

noncomputable section

universe u v

namespace AlgebraicGeometry.Proj.TwistedSections.Cohomology

variable {R : Type v} {A : Type u} [CommRing R] [CommRing A] [Algebra R A]
variable (𝒜 : ℕ → Submodule R A) [GradedAlgebra 𝒜]

end AlgebraicGeometry.Proj.TwistedSections.Cohomology
