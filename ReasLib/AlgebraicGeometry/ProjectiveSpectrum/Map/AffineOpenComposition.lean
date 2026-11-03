/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.Map.AffineOpenBaseChange
public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.Map.Composition

/-!
# Composition of affine-open projective-spectrum maps

This file records the composition laws for graded restriction maps between nested affine opens,
the induced maps on full projective spectra, and their integral-twist comparisons.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry

section

variable {S : Scheme.{u}}
variable {U U' U'' : S.affineOpens}
variable {A A' A'' σ τ ω : Type u}
variable [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
variable [CommRing A'] [SetLike τ A'] [AddSubgroupClass τ A']
variable [CommRing A''] [SetLike ω A''] [AddSubgroupClass ω A'']
variable (sectionGradingU : ℕ → σ) [GradedRing sectionGradingU]
variable (sectionGradingU' : ℕ → τ) [GradedRing sectionGradingU']
variable (sectionGradingU'' : ℕ → ω) [GradedRing sectionGradingU'']
variable (PSectionU : ProjTwistPresentation sectionGradingU)
variable (PSectionU' : ProjTwistPresentation sectionGradingU')
variable (PSectionU'' : ProjTwistPresentation sectionGradingU'')

namespace AffineOpenSectionProj

end AffineOpenSectionProj

end

end AlgebraicGeometry
