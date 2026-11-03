/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.DegreeOpen
public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.Twist.BasicOpen
public import ReasLib.AlgebraicGeometry.Scheme.Module.Invertible.Basic

/-!
# Twisting sheaves under a degree-one cover

When the degree-one projective basic opens cover a projective spectrum, the canonical twisting
sheaves are invertible and the canonical multiplication and shift-comparison morphisms are
isomorphisms.
-/

@[expose] public section

open CategoryTheory
open scoped AlgebraicGeometry TensorProduct

noncomputable section

universe u

namespace AlgebraicGeometry

section CanonicalTwists

variable {A : Type u} [CommRing A]
variable (𝒜 : ℕ → Submodule ℤ A) [GradedAlgebra 𝒜]

end CanonicalTwists

namespace Proj.AssociatedModule.ShiftComparison

variable {A M : Type u} [CommRing A] [AddCommGroup M] [Module A M]
variable (𝒜 : ℕ → Submodule ℤ A) [GradedAlgebra 𝒜]
variable (ℳ : ℤ → Submodule ℤ M) [SetLike.GradedSMul 𝒜 ℳ]

end Proj.AssociatedModule.ShiftComparison

end AlgebraicGeometry
