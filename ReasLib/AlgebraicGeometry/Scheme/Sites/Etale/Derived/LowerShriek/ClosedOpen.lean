/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Derived.CompactSupport
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Derived.ClosedOpen

/-!
# Closed–open localization setup for étale pushforward with proper support

A closed immersion and its open complement give the two pieces of a
closed–open decomposition. This module chooses compactifications over the
same base for the ambient scheme and both pieces. It collects the hypotheses
for extension by zero on the open piece, inverse and direct image on the
closed piece, and right-derived direct image along the three proper maps.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor
open CategoryTheory.Pretriangulated
open AlgebraicGeometry AlgebraicGeometry.Scheme

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Etale

variable {Y : Scheme.{u}} (X : Over Y) (P : Compactification.Of Y X)
variable {Z : Scheme.{u}} (i : Z ⟶ X.left) (Λ : Type u) [CommRing Λ]
variable [IsClosedImmersion i]
variable [hsep : IsSeparated X.hom] [hft : Scheme.Hom.FiniteType X.hom]
variable [hY : CompactSpace Y] [hYqs : QuasiSeparatedSpace Y]
variable [hX : CompactSpace X.left] [hXqs : QuasiSeparatedSpace X.left]
variable [hU : CompactSpace (closedImmersionComplement i).toScheme]
variable (Pg : Compactification.Of Y
  (⟨(closedImmersionComplement i).toScheme, ⟨⟨⟩⟩,
    (closedImmersionComplement i).ι ≫ X.hom⟩ : Over Y))
variable (Ph : Compactification.Of Y (⟨Z, ⟨⟨⟩⟩, i ≫ X.hom⟩ : Over Y))
variable [HasSheafify X.left.smallEtaleTopology (ModuleCat.{u} Λ)]
variable [∀ U : X.left.Etale,
  HasWeakSheafify (X.left.smallEtaleTopology.over U) (ModuleCat.{u} Λ)]
variable [HasDerivedCategory (Sheaf X.left.smallEtaleTopology (ModuleCat.{u} Λ))]
variable [HasSheafify P.obj.right.left.smallEtaleTopology (ModuleCat.{u} Λ)]
variable [∀ U : P.obj.right.left.Etale,
  HasWeakSheafify (P.obj.right.left.smallEtaleTopology.over U) (ModuleCat.{u} Λ)]
variable [HasDerivedCategory
  (Sheaf P.obj.right.left.smallEtaleTopology (ModuleCat.{u} Λ))]
variable [HasSheafify Y.smallEtaleTopology (ModuleCat.{u} Λ)]
variable [∀ U : Y.Etale,
  HasWeakSheafify (Y.smallEtaleTopology.over U) (ModuleCat.{u} Λ)]
variable [HasDerivedCategory (Sheaf Y.smallEtaleTopology (ModuleCat.{u} Λ))]
variable [∀ F : X.left.Etaleᵒᵖ ⥤ ModuleCat.{u} Λ,
  (etaleRestriction (Compactification.Of.ι P)).op.HasLeftKanExtension F]

variable [((smallEtalePullback P.obj.right.hom).sheafPushforwardContinuous
    (ModuleCat.{u} Λ) Y.smallEtaleTopology
    P.obj.right.left.smallEtaleTopology).Additive]
variable [HasRightDerivedFunctor
  (RightDerived.Cochain.toDerived
    ((smallEtalePullback P.obj.right.hom).sheafPushforwardContinuous
      (ModuleCat.{u} Λ) Y.smallEtaleTopology
      P.obj.right.left.smallEtaleTopology))
  (HomologicalComplex.quasiIso
    (Sheaf P.obj.right.left.smallEtaleTopology (ModuleCat.{u} Λ))
    (ComplexShape.up ℤ))]
variable [∀ F : (closedImmersionComplement i).toScheme.Etaleᵒᵖ ⥤ ModuleCat.{u} Λ,
  (etaleRestriction (closedImmersionComplement i).ι).op.HasLeftKanExtension F]
variable [∀ G : X.left.Etaleᵒᵖ ⥤ ModuleCat.{u} Λ,
  (smallEtalePullback i).op.HasLeftKanExtension G]
variable [HasSheafify Z.smallEtaleTopology (ModuleCat.{u} Λ)]
variable [HasSheafify
  (closedImmersionComplement i).toScheme.smallEtaleTopology (ModuleCat.{u} Λ)]
variable [HasDerivedCategory (Sheaf Z.smallEtaleTopology (ModuleCat.{u} Λ))]
variable [HasDerivedCategory
  (Sheaf (closedImmersionComplement i).toScheme.smallEtaleTopology
    (ModuleCat.{u} Λ))]
variable [∀ U : Z.Etale,
  HasWeakSheafify (Z.smallEtaleTopology.over U) (ModuleCat.{u} Λ)]
variable [∀ U : (closedImmersionComplement i).toScheme.Etale,
  HasWeakSheafify
    ((closedImmersionComplement i).toScheme.smallEtaleTopology.over U)
    (ModuleCat.{u} Λ)]

variable [((smallEtalePullback i).sheafPullback (ModuleCat.{u} Λ)
    X.left.smallEtaleTopology Z.smallEtaleTopology).Additive]
variable [PreservesFiniteLimits
  ((smallEtalePullback i).sheafPullback (ModuleCat.{u} Λ)
    X.left.smallEtaleTopology Z.smallEtaleTopology)]
variable [PreservesFiniteColimits
  ((smallEtalePullback i).sheafPullback (ModuleCat.{u} Λ)
    X.left.smallEtaleTopology Z.smallEtaleTopology)]
variable [((smallEtalePullback i).sheafPushforwardContinuous (ModuleCat.{u} Λ)
    X.left.smallEtaleTopology Z.smallEtaleTopology).Additive]
variable [PreservesFiniteLimits
  ((smallEtalePullback i).sheafPushforwardContinuous (ModuleCat.{u} Λ)
    X.left.smallEtaleTopology Z.smallEtaleTopology)]
variable [PreservesFiniteColimits
  ((smallEtalePullback i).sheafPushforwardContinuous (ModuleCat.{u} Λ)
    X.left.smallEtaleTopology Z.smallEtaleTopology)]
variable [X.left.smallEtaleTopology.HasSheafCompose
  (forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u})]

variable [HasSheafify Pg.obj.right.left.smallEtaleTopology (ModuleCat.{u} Λ)]
variable [∀ U : Pg.obj.right.left.Etale,
  HasWeakSheafify (Pg.obj.right.left.smallEtaleTopology.over U) (ModuleCat.{u} Λ)]
variable [HasDerivedCategory
  (Sheaf Pg.obj.right.left.smallEtaleTopology (ModuleCat.{u} Λ))]
variable [∀ F : (closedImmersionComplement i).toScheme.Etaleᵒᵖ ⥤ ModuleCat.{u} Λ,
  (etaleRestriction (Compactification.Of.ι Pg)).op.HasLeftKanExtension F]

variable [((smallEtalePullback Pg.obj.right.hom).sheafPushforwardContinuous
    (ModuleCat.{u} Λ) Y.smallEtaleTopology
    Pg.obj.right.left.smallEtaleTopology).Additive]
variable [HasRightDerivedFunctor
  (RightDerived.Cochain.toDerived
    ((smallEtalePullback Pg.obj.right.hom).sheafPushforwardContinuous
      (ModuleCat.{u} Λ) Y.smallEtaleTopology
      Pg.obj.right.left.smallEtaleTopology))
  (HomologicalComplex.quasiIso
    (Sheaf Pg.obj.right.left.smallEtaleTopology (ModuleCat.{u} Λ))
    (ComplexShape.up ℤ))]
variable [HasSheafify Ph.obj.right.left.smallEtaleTopology (ModuleCat.{u} Λ)]
variable [∀ U : Ph.obj.right.left.Etale,
  HasWeakSheafify (Ph.obj.right.left.smallEtaleTopology.over U) (ModuleCat.{u} Λ)]
variable [HasDerivedCategory
  (Sheaf Ph.obj.right.left.smallEtaleTopology (ModuleCat.{u} Λ))]
variable [∀ F : Z.Etaleᵒᵖ ⥤ ModuleCat.{u} Λ,
  (etaleRestriction (Compactification.Of.ι Ph)).op.HasLeftKanExtension F]

variable [((smallEtalePullback Ph.obj.right.hom).sheafPushforwardContinuous
    (ModuleCat.{u} Λ) Y.smallEtaleTopology
    Ph.obj.right.left.smallEtaleTopology).Additive]
variable [HasRightDerivedFunctor
  (RightDerived.Cochain.toDerived
    ((smallEtalePullback Ph.obj.right.hom).sheafPushforwardContinuous
      (ModuleCat.{u} Λ) Y.smallEtaleTopology
      Ph.obj.right.left.smallEtaleTopology))
  (HomologicalComplex.quasiIso
    (Sheaf Ph.obj.right.left.smallEtaleTopology (ModuleCat.{u} Λ))
    (ComplexShape.up ℤ))]

include hsep hft hY hYqs hX hXqs hU

namespace etaleDerivedLowerShriek

end etaleDerivedLowerShriek

end AlgebraicGeometry.Scheme.Etale

end
