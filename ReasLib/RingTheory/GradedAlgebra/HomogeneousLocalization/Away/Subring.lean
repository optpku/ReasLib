/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.RingTheory.GradedAlgebra.HomogeneousLocalization

/-!
# Homogeneous localization as a subring

For an `ℕ`-graded commutative ring, `HomogeneousLocalization.Away.subring` realizes
the homogeneous localization away from `f` inside the ordinary localization at
the powers of `f`. The subring is the range of the canonical algebra map.
-/

@[expose] public section

universe u v

namespace HomogeneousLocalization.Away

variable {A : Type u} {σ : Type v}
variable [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
variable (𝒜 : ℕ → σ) [GradedRing 𝒜]

/-- The homogeneous localization embeds as a subring of the ordinary localization at powers of `f`. -/
def subring (f : A) : Subring (Localization (Submonoid.powers f)) :=
  (algebraMap (HomogeneousLocalization.Away 𝒜 f) (Localization (Submonoid.powers f))).range

end HomogeneousLocalization.Away
