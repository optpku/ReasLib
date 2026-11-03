/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.Module.BasicOpenExtension
import StacksCheckRecall

@[expose] public section

universe u v

section

variable {A : Type u} {σ : Type v} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
variable (𝒜 : ℕ → σ) [GradedRing 𝒜]

/- Definition 27.8.3 (`01M6`): the homogeneous spectrum of a graded ring, equipped with its
canonical structure sheaf, is the scheme `AlgebraicGeometry.Proj 𝒜`. -/
@[stacks 01M6] #check (AlgebraicGeometry.Proj 𝒜 : AlgebraicGeometry.Scheme)

/- The standard basic open attached to a homogeneous element. -/
#check (AlgebraicGeometry.Proj.basicOpen 𝒜 :
  A → (AlgebraicGeometry.Proj 𝒜).Opens)

/- The standard basic opens form a basis of the homogeneous spectrum. -/
#check (AlgebraicGeometry.Proj.isBasis_basicOpen 𝒜 :
  TopologicalSpace.Opens.IsBasis (Set.range (AlgebraicGeometry.Proj.basicOpen 𝒜)))

/- The canonical structure sheaf on the homogeneous spectrum. -/
#check (AlgebraicGeometry.ProjectiveSpectrum.Proj.structureSheaf 𝒜 :
  TopCat.Sheaf CommRingCat (ProjectiveSpectrum.top 𝒜))

/- The set of standard basic opens used by the extension construction. -/
#check (AlgebraicGeometry.Proj.basicOpenBasis 𝒜 :
  Set ((AlgebraicGeometry.Proj 𝒜).Opens))

/- Restriction of the canonical ring sheaf to the standard basic-open basis. -/

/- The canonical basic-open ring sheaf. -/

/- Extension after restriction recovers the canonical structure sheaf. -/

/- Explicit module-sheaf data on the standard basic opens. -/

/- The generic basis extension applied to the canonical basic-open ring sheaf. -/

/- The canonical identification of the extended restricted ring sheaf with the structure sheaf. -/

/- Scalar restriction transports an extended module to the canonical structure sheaf. -/

/- Applying this construction to the basic-open object `~M` gives the associated
`𝒪_{Proj(𝒜)}`-module sheaf on all opens. -/

end
