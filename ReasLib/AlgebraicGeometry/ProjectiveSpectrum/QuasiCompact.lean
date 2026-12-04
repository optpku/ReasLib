/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic

/-!
# Affine open covers of `Proj`

This module re-exports Mathlib's basic results on the projective spectrum of a graded ring.
These include the open cover by `D₊(f)` for homogeneous elements `f` of positive degree,
with each chart identified with the spectrum of the degree-zero part of the localization at `f`.
-/

@[expose] public section

universe u v

namespace AlgebraicGeometry.Proj

section

variable {A : Type u} {σ : Type v} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
variable (𝒜 : ℕ → σ) [GradedRing 𝒜]

end

end AlgebraicGeometry.Proj
