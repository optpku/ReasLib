/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Basis.Extension

/-!
# Extending module sheaves from the basic opens of `Proj`

This file specializes extension from a topological basis to the canonical basic-open basis of a
projective spectrum and transports the result to its canonical structure sheaf.
-/

@[expose] public section

open CategoryTheory TopologicalSpace

noncomputable section

universe u v

namespace AlgebraicGeometry.Proj

variable {A : Type u} {σ : Type v} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
variable (𝒜 : ℕ → σ) [GradedRing 𝒜]

/-- The canonical basis of standard basic opens of `Proj 𝒜`. -/
def basicOpenBasis : Set ((AlgebraicGeometry.Proj 𝒜).Opens) :=
  Set.range (basicOpen 𝒜)

end AlgebraicGeometry.Proj
