/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.Map.ClosedImmersion

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry

section

variable {A B σ τ : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
  [CommRing B] [SetLike τ B] [AddSubgroupClass τ B]
  {𝒜 : ℕ → σ} {ℬ : ℕ → τ} [GradedRing 𝒜] [GradedRing ℬ]
  {P𝒜 : ProjTwistPresentation 𝒜} {Pℬ : ProjTwistPresentation ℬ}
  {ψ : 𝒜 →+*ᵍ ℬ}

/- Lemma 27.11.5 (1): eventual degreewise surjectivity makes the natural map domain all of
`Proj ℬ`. -/
@[stacks 01N1] #check
  (AlgebraicGeometry.projMapDomain_eq_top_of_eventually_surjective :
    (∃ N : ℕ, ∀ d ≥ N, Function.Surjective (ψ.gradedAddHom d)) →
      projMapDomain ψ = ⊤)

/- The induced map on the full target projective spectrum is a closed immersion. -/

/- If the source is generated in degree one over degree zero, each integral-twist comparison
on the full target projective spectrum is an isomorphism. -/

end

end AlgebraicGeometry
