/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.Twist.FromSections
public import stacks_project.Chap27.«27_12_0_3»
import StacksCheckRecall

@[expose] public section

universe u

namespace AlgebraicGeometry

variable {A σ : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
variable (𝒜 : ℕ → σ) [GradedRing 𝒜]
variable {Y : Scheme.{u}}

/-- The chosen degree twist, first restricted to the degree open and then pulled back along a
morphism to that open. -/
noncomputable abbrev degreeOpenTwistPullback (d : ℕ)
    (φd : Y ⟶ (Proj.degreeOpen 𝒜 d).toScheme) (P : ProjTwistPresentation 𝒜) : Y.Modules :=
  (Scheme.Modules.pullback φd).obj
    ((Scheme.Modules.pullback (Proj.degreeOpen 𝒜 d).ι).obj (P.actualTwist d))

/- Lemma 27.12.1: a grading-preserving map from the `d`th Veronese ring whose degree-one
sections generate an invertible module determines a unique morphism to the degree-`d` open of
`Proj 𝒜` and a unique compatible isomorphism from the pulled-back degree twist. -/

end AlgebraicGeometry
