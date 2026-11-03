/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.Map.DegreeMul
public import ReasLib.RingTheory.GradedAlgebra.Veronese.Internal

/-! # The projective spectrum of a positive Veronese subring -/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry

section veroneseInclusion

variable {A σ : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
  (𝒜 : ℕ → σ) [GradedRing 𝒜]

end veroneseInclusion

end AlgebraicGeometry
