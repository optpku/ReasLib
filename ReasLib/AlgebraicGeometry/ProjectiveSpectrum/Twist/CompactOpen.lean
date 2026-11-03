/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.Twist.RatioOpenSections

/-!
# Compact opens and projective twisting sheaves

Compact opens of a projective spectrum lie in a ratio open of some positive degree. On every
open contained in such a ratio open, canonical twists and their standard maps retain the
invertibility, isomorphism, and nonvanishing-open properties needed to describe the topology.
-/

@[expose] public section

open CategoryTheory
open AlgebraicGeometry
open Scheme.Modules
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry

section CompactContainment

variable {A σ : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
variable (𝒜 : ℕ → σ) [GradedRing 𝒜]

end CompactContainment

section CanonicalTwists

variable {A : Type u} [CommRing A]
variable (𝒜 : ℕ → Submodule ℤ A) [GradedAlgebra 𝒜]

namespace Proj.AssociatedModule

end Proj.AssociatedModule

end CanonicalTwists

namespace Proj.AssociatedModule.ShiftComparison

variable {A M : Type u} [CommRing A] [AddCommGroup M] [Module A M]
variable (𝒜 : ℕ → Submodule ℤ A) [GradedAlgebra 𝒜]
variable (ℳ : ℤ → Submodule ℤ M) [SetLike.GradedSMul 𝒜 ℳ]

end Proj.AssociatedModule.ShiftComparison

end AlgebraicGeometry
