/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.RingTheory.Noetherian.Defs
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Constructible
public import ReasLib.CategoryTheory.ObjectProperty.FullSubcategory.Restriction
public import ReasLib.CategoryTheory.Sites.LocallyConstant.Finite
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Proetale.Constructible
public import ReasLib.AlgebraicGeometry.Scheme.ProEtale.ModulePullback
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.ProEtaleComparison

/-!
# Restricted inverse image of constructible module sheaves

Inverse image `ε⁻¹` along `etaleToProEt` preserves constructible sheaves of
`Λ`-modules, and therefore restricts to a functor between the corresponding
full subcategories of sheaves on `X.Etale` and `X.ProEt`.
-/

@[expose] public section

open CategoryTheory
open AlgebraicGeometry
open CategoryTheory.Sheaf

noncomputable section

universe u w

namespace AlgebraicGeometry.Scheme

/-- Inverse image of a sheaf of `Λ`-modules along a scheme morphism, induced by
small étale base change. -/
abbrev etaleModuleRestrict {X Y : Scheme.{u}} {Λ : Type w} [Ring Λ] (f : Y ⟶ X)
    [∀ P : X.Etaleᵒᵖ ⥤ ModuleCat.{w} Λ, (smallEtalePullback f).op.HasLeftKanExtension P]
    [HasWeakSheafify Y.smallEtaleTopology (ModuleCat.{w} Λ)]
    (F : Sheaf X.smallEtaleTopology (ModuleCat.{w} Λ)) :
    Sheaf Y.smallEtaleTopology (ModuleCat.{w} Λ) :=
  ((smallEtalePullback f).sheafPullback (ModuleCat.{w} Λ)
    X.smallEtaleTopology Y.smallEtaleTopology).obj F

variable (X : Scheme.{u}) (Λ : Type w) [Ring Λ] [IsNoetherianRing Λ]
variable [∀ Y : Scheme.{u}, HasWeakSheafify Y.smallEtaleTopology (ModuleCat.{w} Λ)]
variable [∀ (Y : Scheme.{u}) (U : Y.Etale),
    HasWeakSheafify (Y.smallEtaleTopology.over U) (ModuleCat.{w} Λ)]
variable [∀ {Y : Scheme.{u}} (f : Y ⟶ X) (P : X.Etaleᵒᵖ ⥤ ModuleCat.{w} Λ),
    (smallEtalePullback f).op.HasLeftKanExtension P]
variable [∀ Y : Scheme.{u}, HasWeakSheafify (ProEt.topology Y) (ModuleCat.{w} Λ)]
variable [∀ (Y : Scheme.{u}) (U : Y.ProEt),
    HasWeakSheafify ((ProEt.topology Y).over U) (ModuleCat.{w} Λ)]
variable [∀ {Y : Scheme.{u}} (f : Y ⟶ X) (P : X.ProEtᵒᵖ ⥤ ModuleCat.{w} Λ),
    (ProEt.baseChange f).op.HasLeftKanExtension P]
variable [∀ F : X.Etaleᵒᵖ ⥤ ModuleCat.{w} Λ, (etaleToProEt X).op.HasLeftKanExtension F]

/-- Constructible sheaves of `Λ`-modules on the small étale site of `X`, in the
sense of `IsConstructibleEtaleModule` with canonical restriction and finite-type
locally constant models. -/
abbrev constructibleEtaleModule :
    ObjectProperty (Sheaf X.smallEtaleTopology (ModuleCat.{w} Λ)) :=
  fun F ↦ IsConstructibleEtaleModule (fun {_} f ↦ etaleModuleRestrict f)
    (fun {_} G ↦ IsFiniteTypeLocallyConstantModule G) F

end AlgebraicGeometry.Scheme
