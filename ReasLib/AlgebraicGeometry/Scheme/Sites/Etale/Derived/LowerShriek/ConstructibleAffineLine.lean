/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.AlgebraicGeometry.AffineSpace
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Constructible
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Derived.CompactSupport
public import ReasLib.CategoryTheory.DerivedCategory.CohomologyIn.Basic

/-!
# Compact support on the relative affine line

This module sets up the study of constructibility for compactly supported
direct image along the affine line over an affine base. It fixes a sheaf
of modules over a Noetherian coefficient ring and a compactification of
the projection. The hypotheses provide extension by zero into the
compactification, the right-derived proper direct image and small étale
inverse images over the line and its base.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open CategoryTheory.Functor
open AlgebraicGeometry
open AlgebraicGeometry.Scheme

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Etale.Derived

variable {Y : Scheme.{u}}
variable [hAffine : IsAffine Y]
variable {Λ : Type u} [CommRing Λ] [hNoetherian : IsNoetherianRing Λ]
variable (F : Sheaf (Over.mk (𝔸(ULift.{u} (Fin 1); Y) ↘ Y)).left.smallEtaleTopology (ModuleCat.{u} Λ))
variable (P : Compactification.Of Y (Over.mk (𝔸(ULift.{u} (Fin 1); Y) ↘ Y)))
variable [HasSheafify (Over.mk (𝔸(ULift.{u} (Fin 1); Y) ↘ Y)).left.smallEtaleTopology (ModuleCat.{u} Λ)]
variable [HasDerivedCategory
  (Sheaf (Over.mk (𝔸(ULift.{u} (Fin 1); Y) ↘ Y)).left.smallEtaleTopology (ModuleCat.{u} Λ))]
variable [HasSheafify (Over.left (P.obj.right)).smallEtaleTopology (ModuleCat.{u} Λ)]
variable [HasDerivedCategory
  (Sheaf (Over.left (P.obj.right)).smallEtaleTopology (ModuleCat.{u} Λ))]
variable [HasSheafify Y.smallEtaleTopology (ModuleCat.{u} Λ)]
variable [HasDerivedCategory (Sheaf Y.smallEtaleTopology (ModuleCat.{u} Λ))]
variable [∀ G : (Over.mk (𝔸(ULift.{u} (Fin 1); Y) ↘ Y)).left.Etaleᵒᵖ ⥤ ModuleCat.{u} Λ,
  (etaleRestriction (Compactification.Of.ι P)).op.HasLeftKanExtension G]

variable [((smallEtalePullback (Over.hom (P.obj.right))).sheafPushforwardContinuous
    (ModuleCat.{u} Λ) Y.smallEtaleTopology
    (Over.left (P.obj.right)).smallEtaleTopology).Additive]
variable [HasRightDerivedFunctor
  (RightDerived.Cochain.toDerived
    ((smallEtalePullback (Over.hom (P.obj.right))).sheafPushforwardContinuous
      (ModuleCat.{u} Λ) Y.smallEtaleTopology
      (Over.left (P.obj.right)).smallEtaleTopology))
  (HomologicalComplex.quasiIso
    (Sheaf (Over.left (P.obj.right)).smallEtaleTopology (ModuleCat.{u} Λ))
    (ComplexShape.up ℤ))]
variable [∀ Z : Scheme.{u}, HasWeakSheafify Z.smallEtaleTopology (ModuleCat.{u} Λ)]
variable [∀ (Z : Scheme.{u}) (V : Z.Etale),
  HasWeakSheafify (Z.smallEtaleTopology.over V) (ModuleCat.{u} Λ)]
variable [∀ (Z : Scheme.{u}) (g : Z ⟶ Y) (G : Y.Etaleᵒᵖ ⥤ ModuleCat.{u} Λ),
  (smallEtalePullback g).op.HasLeftKanExtension G]
variable [∀ (Z : Scheme.{u}) (g : Z ⟶ (Over.mk (𝔸(ULift.{u} (Fin 1); Y) ↘ Y)).left)
    (G : (Over.mk (𝔸(ULift.{u} (Fin 1); Y) ↘ Y)).left.Etaleᵒᵖ ⥤ ModuleCat.{u} Λ),
  (smallEtalePullback g).op.HasLeftKanExtension G]
variable [(Over.mk (𝔸(ULift.{u} (Fin 1); Y) ↘ Y)).left.smallEtaleTopology.HasSheafCompose
  (forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u})]

include hAffine hNoetherian

end AlgebraicGeometry.Scheme.Etale.Derived

end
