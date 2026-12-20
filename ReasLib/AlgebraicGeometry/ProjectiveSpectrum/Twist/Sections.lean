/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.Twist.Presentation
public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.Twist.BasicOpen
public import ReasLib.AlgebraicGeometry.Scheme.Module.Sections.Open
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.NonvanishingOpen
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.FiniteFreeRetract
public import ReasLib.CategoryTheory.Monoidal.Flat
public import ReasLib.CategoryTheory.Monoidal.Invertible.Closed

/-!
# Sections of twisting sheaves on projective spectra

This module constructs sections of chosen and canonical twisting sheaves and records the
nonvanishing open of a canonical twist section after restriction to an open subscheme.
-/

@[expose] public section

open CategoryTheory
open AlgebraicGeometry
open Scheme.Modules

noncomputable section

universe u

namespace AlgebraicGeometry

section Presentation

variable {A σ : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
variable (𝒜 : ℕ → σ) [GradedRing 𝒜]

/-- Restrict the section of a chosen twist associated to a homogeneous element to an open
subscheme of the projective spectrum. -/
noncomputable def projTwistSectionOnOpen
    (W : (Proj 𝒜).Opens) (P : ProjTwistPresentation 𝒜) {d n : ℕ} (f : 𝒜 (n * d)) :
    Γ((Scheme.Modules.restrictFunctor W.ι).obj
      (P.actualTwist ((n : ℤ) * (d : ℤ))), ⊤) :=
  (Scheme.Modules.globalSectionsRestrict W
    (P.actualTwist ((n : ℤ) * (d : ℤ)))).hom
    ((AddCommGrpCat.Hom.hom (P.actualSectionMap (n * d))) f)

end Presentation

namespace Proj.AssociatedModule

variable {A : Type u} [CommRing A]
variable (𝒜 : ℕ → Submodule ℤ A) [GradedAlgebra 𝒜]

end Proj.AssociatedModule

end AlgebraicGeometry
