/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.Twist.FromSections
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.GradedSections.Grading
public import ReasLib.AlgebraicGeometry.Scheme.Module.Pullback.InvertiblePower
public import ReasLib.AlgebraicGeometry.Scheme.Module.SectionRingProj

/-!
# Morphisms to projective spectra from sections of an invertible module

A graded homomorphism into the tensor-power section ring determines a canonical open domain and
a canonical projective-spectrum morphism together with its comparison of integral twists.
-/

@[expose] public section

open AlgebraicGeometry
open CategoryTheory
open CategoryTheory.MonoidalCategory
open Opposite
open scoped AlgebraicGeometry DirectSum

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {A σ : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
variable (𝒜 : ℕ → σ) [GradedRing 𝒜]
variable {T : Scheme.{u}} (L : T.Modules) 

namespace ProjSectionMap

variable {𝒜 L}
variable {P : ProjTwistPresentation 𝒜}

namespace IsCanonical

end IsCanonical

end ProjSectionMap

namespace ProjSectionMap

variable {𝒜 L}
variable {P : ProjTwistPresentation 𝒜}

namespace IsCanonical

end IsCanonical

end ProjSectionMap

end AlgebraicGeometry.Scheme.Modules

namespace AlgebraicGeometry

variable {A σ : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
variable (𝒜 : ℕ → σ) [GradedRing 𝒜]
variable {T : Scheme.{u}} (L : T.Modules) 

end AlgebraicGeometry
