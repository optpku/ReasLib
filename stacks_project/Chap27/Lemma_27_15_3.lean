/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.Map.AffineOpenComposition
public import stacks_project.Chap27.Lemma_27_15_2

@[expose] public section

open AlgebraicGeometry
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

/- Lemma 27.15.3: for three nested affine opens, the projective-spectrum map induced by direct
restriction is the composite of the maps induced by successive restrictions. -/

/- The corresponding integral-twist comparison for direct restriction is the transported
pullback composite of the comparisons for the two successive restrictions. -/

end

end AlgebraicGeometry
