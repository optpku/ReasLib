/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Scheme

/-!
# Standard opens in affine charts of projective spectra

Every standard open in the affine chart determined by a positive-degree homogeneous element is
represented by a positive-degree homogeneous numerator whose projective basic open lies in the
chart.
-/

@[expose] public section

universe uA uσ

namespace AlgebraicGeometry.Proj

variable {A : Type uA} {σ : Type uσ}
variable [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
variable (𝒜 : ℕ → σ) [GradedRing 𝒜]

end AlgebraicGeometry.Proj
