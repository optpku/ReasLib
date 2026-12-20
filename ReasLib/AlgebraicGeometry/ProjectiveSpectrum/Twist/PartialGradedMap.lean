/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.Twist.CanonicalAlgebra

/-! # Fraction-induced Serre maps on the natural projective domain -/

@[expose] public section
open CategoryTheory AlgebraicGeometry Opposite
noncomputable section
universe u

namespace AlgebraicGeometry.Proj.AssociatedModule.GradedMap

variable {A B : Type u} [CommRing A] [CommRing B]
variable {𝒜 : ℕ → Submodule ℤ A} {ℬ : ℕ → Submodule ℤ B}
variable [GradedAlgebra 𝒜] [GradedAlgebra ℬ]

/-- The open of the ambient target on which inverse-image sections are evaluated. -/
def partialSectionOpen (ψ : 𝒜 →+*ᵍ ℬ) (U : (Proj 𝒜).Opens) : (Proj ℬ).Opens :=
  (projMapDomain ψ).ι ''ᵁ (projMapMap ψ ⁻¹ᵁ U)

end AlgebraicGeometry.Proj.AssociatedModule.GradedMap
