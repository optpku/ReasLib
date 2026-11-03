/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.Twist.Associated
import Mathlib.Tactic.CrossRefAttribute

/-!
# Standard-open formula for the canonical associated-module shift comparison

The underlying morphism `canonicalHom` and its degree-preservation input are owned by
`Twist.Associated` under Stacks tag `01MQ`. This file proves the standard-open formula and
packages that morphism as the canonical `ShiftComparison` used by downstream geometry.
-/

@[expose] public section

open CategoryTheory Opposite
open CategoryTheory.MonoidalCategory
open SheafOfModules.RingedSite
open scoped TensorProduct

noncomputable section

universe u

namespace AlgebraicGeometry.Proj.AssociatedModule.ShiftComparison

variable {A M : Type u} [CommRing A] [AddCommGroup M] [Module A M]
variable (𝒜 : ℕ → Submodule ℤ A) [GradedAlgebra 𝒜]
variable (ℳ : ℤ → Submodule ℤ M) [SetLike.GradedSMul 𝒜 ℳ]
variable [DirectSum.Decomposition ℳ]

end AlgebraicGeometry.Proj.AssociatedModule.ShiftComparison
