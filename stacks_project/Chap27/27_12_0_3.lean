/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.Twist.DegreeOpenSections
import StacksCheckRecall

@[expose] public section

universe u

variable {A σ : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]

open CategoryTheory

namespace AlgebraicGeometry

variable (𝒜 : ℕ → σ) [GradedRing 𝒜]
variable {Y : Scheme.{u}}

/-- The `d`th Veronese subring of a graded ring, with degree-`n` piece `𝒜 (n * d)`. -/
abbrev projMorphismVeronese (d : ℕ) : Type u :=
  GradedRing.Veronese 𝒜 d

/-- A factorization of a fixed morphism to `Proj 𝒜` through the degree-`d` open. -/
structure ProjMorphismPsiFactorization (φ : Y ⟶ Proj 𝒜) (d : ℕ) where
  /-- The morphism from the source scheme to the degree-`d` open. -/
  toDegreeOpen : Y ⟶ (Proj.degreeOpen 𝒜 d).toScheme
  /-- The composite through the degree-`d` open is the original morphism. -/
  fac : toDegreeOpen ≫ (Proj.degreeOpen 𝒜 d).ι = φ

namespace ProjMorphismPsiFactorization

/-- A morphism to a degree open gives the corresponding factorization of its composite with the
open immersion into `Proj 𝒜`. -/
def forComposite (d : ℕ) (toDegreeOpen : Y ⟶ (Proj.degreeOpen 𝒜 d).toScheme) :
    ProjMorphismPsiFactorization 𝒜
      (toDegreeOpen ≫ (Proj.degreeOpen 𝒜 d).ι) d where
  toDegreeOpen := toDegreeOpen
  fac := rfl

/-- The stored lift of a factorization composes with the degree-open immersion to the fixed
morphism into `Proj 𝒜`. -/
theorem spec {φ : Y ⟶ Proj 𝒜} {d : ℕ}
    (factorization : ProjMorphismPsiFactorization 𝒜 φ d) :
    factorization.toDegreeOpen ≫ (Proj.degreeOpen 𝒜 d).ι = φ :=
  factorization.fac

end ProjMorphismPsiFactorization

namespace ProjMorphismPsiComparison

end ProjMorphismPsiComparison

/-- The degree-`n` section map obtained by restricting the degree-`n * d` twist to the degree
open and then pulling it back along a chosen factorization. -/
noncomputable def projMorphismPsiDegreeMap (P : ProjTwistPresentation 𝒜)
    (φ : Y ⟶ Proj 𝒜) (d : ℕ) (factorization : ProjMorphismPsiFactorization 𝒜 φ d)
    (n : ℕ) :
    AddCommGrpCat.of (𝒜 (n * d)) ⟶
      Scheme.Modules.globalSections
        ((Scheme.Modules.pullback factorization.toDegreeOpen).obj
          ((Scheme.Modules.pullback (Proj.degreeOpen 𝒜 d).ι).obj
            (P.actualTwist (n * d)))) :=
  P.actualSectionMap (n * d) ≫
    Scheme.Modules.globalSectionsPullback (Proj.degreeOpen 𝒜 d).ι
      (P.actualTwist (n * d)) ≫
    Scheme.Modules.globalSectionsPullback factorization.toDegreeOpen
      ((Scheme.Modules.pullback (Proj.degreeOpen 𝒜 d).ι).obj
        (P.actualTwist (n * d)))

end AlgebraicGeometry

#check (GradedRing.Veronese :
  (𝒜 : ℕ → σ) → [GradedRing 𝒜] → ℕ → Type u)

#check (GradedRing.Veronese.one :
  (𝒜 : ℕ → σ) → [GradedRing 𝒜] → (d : ℕ) →
    GradedRing.Veronese.degree 𝒜 d 0)

#check (GradedRing.Veronese.mul :
  (𝒜 : ℕ → σ) → [GradedRing 𝒜] → (d m n : ℕ) →
    GradedRing.Veronese.degree 𝒜 d m →
      GradedRing.Veronese.degree 𝒜 d n →
        GradedRing.Veronese.degree 𝒜 d (m + n))

#check (GradedRing.Veronese.instGOne :
  (𝒜 : ℕ → σ) → [GradedRing 𝒜] → (d : ℕ) →
    GradedMonoid.GOne (GradedRing.Veronese.degree 𝒜 d))

#check (AlgebraicGeometry.Proj.DegreeOpenFactorization :
  (𝒜 : ℕ → σ) → [GradedRing 𝒜] → AlgebraicGeometry.Scheme.{u} → Type u)

#check (AlgebraicGeometry.Proj.DegreeOpenFactorization.pullbackTwistSection :
  (𝒜 : ℕ → σ) → [GradedRing 𝒜] → {Y : AlgebraicGeometry.Scheme.{u}} →
    AlgebraicGeometry.ProjTwistPresentation 𝒜 →
      AlgebraicGeometry.Proj.DegreeOpenFactorization 𝒜 Y → ℤ → Type u)

#check (AlgebraicGeometry.Proj.DegreeOpenFactorization.pullbackVeroneseTwistSection :
  (𝒜 : ℕ → σ) → [GradedRing 𝒜] → {Y : AlgebraicGeometry.Scheme.{u}} →
    AlgebraicGeometry.ProjTwistPresentation 𝒜 →
      AlgebraicGeometry.Proj.DegreeOpenFactorization 𝒜 Y → ℕ → Type u)

#check (AlgebraicGeometry.Proj.DegreeOpenFactorization.lineBundle :
  (𝒜 : ℕ → σ) → [GradedRing 𝒜] → {Y : AlgebraicGeometry.Scheme.{u}} →
    AlgebraicGeometry.ProjTwistPresentation 𝒜 →
      AlgebraicGeometry.Proj.DegreeOpenFactorization 𝒜 Y → Y.Modules)

/- 27.12.0.3: For `φ = x.toProj 𝒜` and `d = x.degree`, the Veronese ring maps to the
tensor-power section ring of the pulled-back degree-`d` twist. -/

