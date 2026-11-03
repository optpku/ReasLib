/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.BasicOpen
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry
open CategoryTheory
open scoped AlgebraicGeometry

noncomputable section

universe u v w z

section

variable {A : Type u} {σ : Type v}
variable [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]

/- Lemma 27.8.1: an inclusion of positive-degree projective basic opens induces the
canonical localization comparisons, their geometric and module compatibilities, finite
standard-open refinements, and the degree-zero unit-ideal covering criterion. -/
@[stacks 01M4] #check
  (AlgebraicGeometry.isUnit_localizationAway_of_basicOpen_le :
    ∀ (𝒜 : ℕ → σ) [GradedRing 𝒜] {f g : A} {m n : ℕ},
      f ∈ 𝒜 m → 0 < m → g ∈ 𝒜 n → 0 < n →
      Proj.basicOpen 𝒜 g ≤ Proj.basicOpen 𝒜 f →
      IsUnit (algebraMap A (Localization.Away g) f))

#check
  (AlgebraicGeometry.localizationAwayToAwayAlgHom :
    ∀ (𝒜 : ℕ → σ) [GradedRing 𝒜] {f g : A} {m n : ℕ},
      f ∈ 𝒜 m → 0 < m → g ∈ 𝒜 n → 0 < n →
      Proj.basicOpen 𝒜 g ≤ Proj.basicOpen 𝒜 f →
      Localization.Away f →ₐ[A] Localization.Away g)

section

variable (𝒜 : ℕ → σ) [GradedRing 𝒜] {f g : A}
variable (hgf : Proj.basicOpen 𝒜 g ≤ Proj.basicOpen 𝒜 f)

#check
  (inferInstance : IsOpenImmersion
    ((Proj 𝒜).homOfLE hgf : (Proj.basicOpen 𝒜 g).toScheme ⟶
      (Proj.basicOpen 𝒜 f).toScheme))

end

#check
  (AlgebraicGeometry.localizationAwayToAwayRingHom :
    ∀ (𝒜 : ℕ → σ) [GradedRing 𝒜] {f g : A} {m n : ℕ},
      f ∈ 𝒜 m → 0 < m → g ∈ 𝒜 n → 0 < n →
      Proj.basicOpen 𝒜 g ≤ Proj.basicOpen 𝒜 f →
      Localization.Away f →+* Localization.Away g)

end
