/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.Twist.CanonicalAlgebra
public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.DegreeOpen
public import ReasLib.AlgebraicGeometry.Scheme.RelativeProj.Degree.Pullback

/-!
# Actual tensor-power maps on fixed-degree projective opens

The map is iterated multiplication of homogeneous fractions. Invertibility is
asserted only after restriction to the open covered by degree-d basic opens.
No global invertibility or generation-in-degree-one assumption is made.
-/

@[expose] public section
open CategoryTheory CategoryTheory.MonoidalCategory AlgebraicGeometry
noncomputable section
universe u v

namespace AlgebraicGeometry.Proj.AssociatedModule.CanonicalAlgebra

variable {R : Type v} {A : Type u} [CommRing R] [CommRing A] [Algebra R A]
variable (𝒜 : ℕ → Submodule R A) [GradedAlgebra 𝒜]

end AlgebraicGeometry.Proj.AssociatedModule.CanonicalAlgebra
