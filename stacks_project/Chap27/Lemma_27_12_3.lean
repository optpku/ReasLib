/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.Twist.MorphismDatum
public import stacks_project.Chap27.Lemma_27_12_2

@[expose] public section

noncomputable section

universe u

namespace AlgebraicGeometry

open CategoryTheory

variable {A σ : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
variable (𝒜 : ℕ → σ) [GradedRing 𝒜]
variable {Y : Scheme.{u}}

namespace DegreeOneProjDatum

end DegreeOneProjDatum

end AlgebraicGeometry

section

open CategoryTheory

variable {A σ : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
variable (𝒜 : ℕ → σ) [GradedRing 𝒜]
variable {Y : AlgebraicGeometry.Scheme.{u}}

/- Lemma 27.12.3: if a graded ring is generated over its degree-zero piece by its degree-one
piece, then strict-equivalence classes of invertible modules with generating degree-preserving
section maps and morphisms to its projective spectrum determine one another uniquely. -/

end
