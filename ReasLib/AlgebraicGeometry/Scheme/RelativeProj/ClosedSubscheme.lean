/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Graded.Commutative
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Graded.Quasicoherent
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.ClosedImmersion
public import ReasLib.AlgebraicGeometry.Scheme.Immersion
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Monoidal.Ringed
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.SheafificationAdjunction
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.TensorUnit
public import ReasLib.CategoryTheory.Monoidal.Invertible
public import ReasLib.CategoryTheory.MonoidalCategory.TensorPower
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.InternalHom
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.FiniteFreeRetract
public import ReasLib.CategoryTheory.Monoidal.Flat
public import ReasLib.CategoryTheory.Monoidal.Invertible.Closed
public import ReasLib.AlgebraicGeometry.Scheme.Module.Quasicoherent.FiniteTypeGeneration
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FinitePresentation.ClosedImmersion
public import ReasLib.AlgebraicGeometry.Scheme.RelativeProj.TwistGluing
public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.Map.ClosedImmersion

/-!
# Closed subschemes of relative projective spectra

This file records the canonical graded map obtained by restricting the twists of a relative
projective spectrum to a closed subscheme, together with its degreewise kernel.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open SheafOfModules.RingedSite

noncomputable section

universe u

namespace AlgebraicGeometry.AffineOpenSectionProj

variable {S : Scheme.{u}} (U : S.affineOpens)
variable {A B σ τ : Type u}
variable [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
variable [CommRing B] [SetLike τ B] [AddSubgroupClass τ B]
variable (𝒢 : ℕ → σ) (ℋ : ℕ → τ) [GradedRing 𝒢] [GradedRing ℋ]
variable (𝒜 ℬ : GradedAlgebraSheaf.{u, u} S.sheaf)
variable (modelA : ∀ d : ℕ,
  (𝒜 (Int.ofNat d)).val.obj (Opposite.op (U : S.Opens)) ≃+ 𝒢 d)
variable (modelB : ∀ d : ℕ,
  (ℬ (Int.ofNat d)).val.obj (Opposite.op (U : S.Opens)) ≃+ ℋ d)
variable (hModelA : IsAffineOpenSectionModel 𝒢 𝒜 U modelA)
variable (hModelB : IsAffineOpenSectionModel ℋ ℬ U modelB)

end AlgebraicGeometry.AffineOpenSectionProj

namespace AlgebraicGeometry.Scheme.RelativeProjTwist.Presentation

variable {S X Z : Scheme.{u}} {p : X ⟶ S}
variable {𝒜 : GradedAlgebraSheaf.{u, u} S.sheaf}
variable {A σ : S.affineOpens → Type u}
variable [∀ U, CommRing (A U)] [∀ U, SetLike (σ U) (A U)]
variable [∀ U, AddSubgroupClass (σ U) (A U)]
variable {sectionGrading : ∀ U : S.affineOpens, ℕ → σ U}
variable [∀ U, GradedRing (sectionGrading U)]
variable {P : ∀ U : S.affineOpens, ProjTwistPresentation (sectionGrading U)}
variable {model : ∀ (U : S.affineOpens) (d : ℕ),
  (𝒜 (Int.ofNat d)).val.obj (Opposite.op (U : S.Opens)) ≃ sectionGrading U d}

/-- The integral twist of a relative projective spectrum restricted to a subscheme. -/
noncomputable def closedSubschemeTwist
    (presentation : RelativeProjTwist.Presentation
      𝒜 A σ sectionGrading P model p)
    (i : Z ⟶ X) (d : ℤ) : Z.Modules :=
  (Scheme.Modules.pullback i).obj (presentation.twistAlgebra d)

/-- The pushforward to the base of a nonnegative twist restricted to a subscheme. -/
noncomputable def closedSubschemeDegreePiece
    (presentation : RelativeProjTwist.Presentation
      𝒜 A σ sectionGrading P model p)
    (i : Z ⟶ X) (d : ℕ) : S.Modules :=
  (Scheme.Modules.pushforward (i ≫ p)).obj
    (presentation.closedSubschemeTwist i (Int.ofNat d))

variable {sectionModel : ∀ (U : S.affineOpens) (d : ℕ),
  (𝒜 (Int.ofNat d)).val.obj (Opposite.op (U : S.Opens)) ≃+ sectionGrading U d}

namespace ClosedSubschemeQuotient

end ClosedSubschemeQuotient

namespace CanonicalClosedSubschemeQuotient

end CanonicalClosedSubschemeQuotient

end AlgebraicGeometry.Scheme.RelativeProjTwist.Presentation
