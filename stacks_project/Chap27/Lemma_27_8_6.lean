/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.StandardOpen
import StacksCheckRecall

@[expose] public section

universe uA uσ

variable {A : Type uA} {σ : Type uσ} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
variable (𝒜 : ℕ → σ) [GradedRing 𝒜]

/- Lemma 27.8.6: every standard open in the affine chart determined by a positive-degree
homogeneous element is induced by a contained projective standard open, and its defining element
has a positive-power homogeneous numerator. -/

