/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.Map.Composition
import StacksCheckRecall

@[expose] public section

open CategoryTheory
open AlgebraicGeometry

universe u

variable {A B C σ τ ω : Type u}
  [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
  [CommRing B] [SetLike τ B] [AddSubgroupClass τ B]
  [CommRing C] [SetLike ω C] [AddSubgroupClass ω C]
  {𝒜 : ℕ → σ} {ℬ : ℕ → τ} {𝒞 : ℕ → ω}
  [GradedRing 𝒜] [GradedRing ℬ] [GradedRing 𝒞]
  (P𝒜 : AlgebraicGeometry.ProjTwistPresentation 𝒜)
  (Pℬ : AlgebraicGeometry.ProjTwistPresentation ℬ)
  (P𝒞 : AlgebraicGeometry.ProjTwistPresentation 𝒞)
  (φ : 𝒜 →+*ᵍ ℬ) (ψ : ℬ →+*ᵍ 𝒞) (n : ℤ)

/- Lemma 27.11.2: for composable graded ring maps, the natural domain of the composite is the
inverse image of the first domain under the second map; the canonical restricted maps compose;
and the canonical twist comparisons compose degreewise. -/

