/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.DegreeOpenFactorization
public import Mathlib.AlgebraicGeometry.Sites.Representability
public import Mathlib.CategoryTheory.RepresentedBy

/-!
# Functors presented by the fixed-degree opens of a projective spectrum

An explicit presentation records a Zariski sheaf, its positive-degree charts, and the comparison
between its values on quasi-compact schemes and factorizations through fixed-degree opens.
-/

@[expose] public section

open CategoryTheory Opposite

noncomputable section

universe u v

namespace AlgebraicGeometry.Proj

variable {A : Type u} {σ : Type v} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
variable (𝒜 : ℕ → σ) [GradedRing 𝒜]

namespace MorphismFunctor

end MorphismFunctor

end AlgebraicGeometry.Proj
