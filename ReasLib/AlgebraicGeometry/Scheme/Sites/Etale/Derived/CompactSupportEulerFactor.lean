/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.LinearAlgebra.Determinant.EulerFactor
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Derived.CompactSupportTrace
public import ReasLib.AlgebraicGeometry.Scheme.AffineStratification
public import ReasLib.AlgebraicGeometry.Scheme.Divisor.LocallyPrincipal
import ReasLib.AlgebraicGeometry.Scheme.Morphism.FinitePresentation.IsoOverOpen
import ReasLib.AlgebraicGeometry.Scheme.StrictTransform
import Mathlib.AlgebraicGeometry.Geometrically.Integral
import ReasLib.AlgebraicGeometry.RingedSpace.Module.FlatOver
import ReasLib.AlgebraicGeometry.Scheme.Module.FiniteLocallyFree.Rank
import Mathlib.RingTheory.Finiteness.Descent
import ReasLib.AlgebraicGeometry.Scheme.Etale.Neighborhood
import ReasLib.AlgebraicGeometry.Scheme.CohenMacaulay
import ReasLib.AlgebraicGeometry.Scheme.Morphism.RelativeDimension
import ReasLib.AlgebraicGeometry.Scheme.Morphism.CohenMacaulay.Locus
import ReasLib.AlgebraicGeometry.Scheme.Blowup.Rees
import ReasLib.AlgebraicGeometry.LocallyRingedSpace.MeromorphicFunction.Pullback
import ReasLib.AlgebraicGeometry.Scheme.Divisor.EffectiveCartier.Affine
import ReasLib.RingTheory.Ideal.AssociatedPrime.Weak
import ReasLib.AlgebraicGeometry.Scheme.Divisor.EffectiveCartier.Sum
import ReasLib.RingTheory.Flatness.LocallyFree.Finite
public import Mathlib.AlgebraicGeometry.Noetherian

/-!
# Affine strata for compactly supported Euler factors

For a scheme over a finite field with a finite affine stratification, this module
forms the reduced scheme of each locally closed stratum and its immersion into
the ambient scheme. It restricts an étale coefficient sheaf by inverse image
along that immersion, giving the stratum and coefficient data used in studying
Euler factors with compact support.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Functor
open AlgebraicGeometry.Scheme AlgebraicGeometry.Scheme.Etale
open AlgebraicGeometry.Scheme.Hom AlgebraicGeometry.SchemeOverField
open CategoryTheory.DerivedCategory CategoryTheory.MonoidalCategory Opposite ComplexShape
open scoped AlgebraicGeometry MonoidalCategory

universe u

noncomputable section

namespace AlgebraicGeometry.SchemeOverField

variable {k : Type u} [Field k] [Fintype k]
variable {p : ℕ} [Fact p.Prime] [CharP k p] [Algebra (ZMod p) k]
variable {Λ : Type u} [CommRing Λ] [Finite Λ] [IsNoetherianRing Λ]
variable [HasColimitsOfSize.{u, u} (ModuleCat.{u} Λ)]
variable [∀ {Y : Scheme.{u}}, HasWeakSheafify Y.smallEtaleTopology (ModuleCat.{u} Λ)]
variable [∀ {Y : Scheme.{u}}, HasSheafify Y.smallEtaleTopology (ModuleCat.{u} Λ)]
variable [∀ {Y : Scheme.{u}} (U : Y.Etale),
    HasWeakSheafify (Y.smallEtaleTopology.over U) (ModuleCat.{u} Λ)]
variable [∀ {Y : Scheme.{u}},
    HasDerivedCategory (Sheaf Y.smallEtaleTopology (ModuleCat.{u} Λ))]
variable [∀ {X Y : Scheme.{u}} (f : X ⟶ Y) (F : Y.Etaleᵒᵖ ⥤ ModuleCat.{u} Λ),
    (smallEtalePullback f).op.HasLeftKanExtension F]
variable [∀ {Y : Scheme.{u}},
    ((sheafSections Y.smallEtaleTopology (ModuleCat.{u} Λ)).obj
      (op (Etale.globalEtale Y))).Additive]
variable [∀ {Y : Scheme.{u}},
    HasRightDerivedFunctor
      (RightDerived.Cochain.toDerived
        ((sheafSections Y.smallEtaleTopology (ModuleCat.{u} Λ)).obj
          (op (Etale.globalEtale Y))))
      (HomologicalComplex.quasiIso
        (Sheaf Y.smallEtaleTopology (ModuleCat.{u} Λ)) (up ℤ))]
variable [∀ Z : Scheme.{u},
    HasInjectiveResolutions (Sheaf Z.smallEtaleTopology AddCommGrpCat.{u})]
variable [∀ {X Y : Scheme.{u}} (f : X ⟶ Y),
    ((smallEtalePullback f).sheafPullback (ModuleCat.{u} Λ)
      Y.smallEtaleTopology X.smallEtaleTopology).Additive]
variable [∀ {X Y : Scheme.{u}} (f : X ⟶ Y),
    PreservesFiniteLimits
      ((smallEtalePullback f).sheafPullback (ModuleCat.{u} Λ)
        Y.smallEtaleTopology X.smallEtaleTopology)]
variable [∀ {X Y : Scheme.{u}} (f : X ⟶ Y),
    PreservesFiniteColimits
      ((smallEtalePullback f).sheafPullback (ModuleCat.{u} Λ)
        Y.smallEtaleTopology X.smallEtaleTopology)]
variable [∀ {A B C : Scheme.{u}} (p : B ⟶ A) (q : C ⟶ B),
    (((smallEtalePullback p).sheafPullback (ModuleCat.{u} Λ)
        A.smallEtaleTopology B.smallEtaleTopology) ⋙
      ((smallEtalePullback q).sheafPullback (ModuleCat.{u} Λ)
        B.smallEtaleTopology C.smallEtaleTopology)).Additive]
variable [∀ {A B C : Scheme.{u}} (p : B ⟶ A) (q : C ⟶ B),
    PreservesFiniteLimits
      (((smallEtalePullback p).sheafPullback (ModuleCat.{u} Λ)
          A.smallEtaleTopology B.smallEtaleTopology) ⋙
        ((smallEtalePullback q).sheafPullback (ModuleCat.{u} Λ)
          B.smallEtaleTopology C.smallEtaleTopology))]
variable [∀ {A B C : Scheme.{u}} (p : B ⟶ A) (q : C ⟶ B),
    PreservesFiniteColimits
      (((smallEtalePullback p).sheafPullback (ModuleCat.{u} Λ)
          A.smallEtaleTopology B.smallEtaleTopology) ⋙
        ((smallEtalePullback q).sheafPullback (ModuleCat.{u} Λ)
          B.smallEtaleTopology C.smallEtaleTopology))]
variable [∀ {X Y : Scheme.{u}} (f : X ⟶ Y),
    (Sheaf.smallEtaleInverseImage f (ModuleCat.{u} Λ)).Additive]
variable [∀ {X Y : Scheme.{u}} (f : X ⟶ Y),
    PreservesFiniteLimits (Sheaf.smallEtaleInverseImage f (ModuleCat.{u} Λ))]
variable [∀ {X Y : Scheme.{u}} (f : X ⟶ Y),
    PreservesFiniteColimits (Sheaf.smallEtaleInverseImage f (ModuleCat.{u} Λ))]
variable [∀ {A B C : Scheme.{u}} (p : B ⟶ A) (q : C ⟶ B),
    (Sheaf.smallEtaleInverseImage p (ModuleCat.{u} Λ) ⋙
      Sheaf.smallEtaleInverseImage q (ModuleCat.{u} Λ)).Additive]
variable [∀ {A B C : Scheme.{u}} (p : B ⟶ A) (q : C ⟶ B),
    PreservesFiniteLimits
      (Sheaf.smallEtaleInverseImage p (ModuleCat.{u} Λ) ⋙
        Sheaf.smallEtaleInverseImage q (ModuleCat.{u} Λ))]
variable [∀ {A B C : Scheme.{u}} (p : B ⟶ A) (q : C ⟶ B),
    PreservesFiniteColimits
      (Sheaf.smallEtaleInverseImage p (ModuleCat.{u} Λ) ⋙
        Sheaf.smallEtaleInverseImage q (ModuleCat.{u} Λ))]
variable [∀ {Y : Scheme.{u}},
    (Y.smallEtaleTopology.W (A := ModuleCat.{u} Λ)).IsMonoidal]

namespace CompactSupport

/-- The reduced scheme of a locally closed affine stratum, with its induced map to the
base field. -/
def stratum (X : SchemeOverField k) (S : FiniteAffineStratification.{u, 0} X.left)
    (i : S.index) : SchemeOverField k :=
  Over.mk (LocallyClosedReduction.ι
    ⟨S.strata i, @IsStratification.locallyClosed X.left _ S.index S.instPartialOrder
      S.strata S.isStratification i⟩ ≫ X.hom)

/-- The canonical immersion of a reduced affine stratum into its ambient scheme. -/
def stratumι (X : SchemeOverField k) (S : FiniteAffineStratification.{u, 0} X.left)
    (i : S.index) : (stratum X S i).left ⟶ X.left :=
  LocallyClosedReduction.ι
    ⟨S.strata i, @IsStratification.locallyClosed X.left _ S.index S.instPartialOrder
      S.strata S.isStratification i⟩

/-- The inverse-image coefficient sheaf on a reduced affine stratum. -/
def stratumSheaf (X : SchemeOverField k) (S : FiniteAffineStratification.{u, 0} X.left)
    (F : Sheaf X.left.smallEtaleTopology (ModuleCat.{u} Λ)) (i : S.index) :
    Sheaf (stratum X S i).left.smallEtaleTopology (ModuleCat.{u} Λ) :=
  (Sheaf.smallEtaleInverseImage (stratumι X S i) (ModuleCat.{u} Λ)).obj F

end CompactSupport

end AlgebraicGeometry.SchemeOverField
