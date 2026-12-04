/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Constructible
public import ReasLib.CategoryTheory.Sites.LocallyConstant.Monoidal

/-!
# Tensor products and constructible étale sheaves

This module re-exports constructibility and the monoidal framework for locally
constant sheaves. For module coefficients, the local setting is a commutative
Noetherian ring and a monoidal sheafification localization, so the tensor
product on presheaves can descend to sheaves.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.MonoidalCategory
open AlgebraicGeometry

universe u w

variable {X : Scheme.{u}}

section Modules

variable {Λ : Type w} [CommRing Λ] [IsNoetherianRing Λ]
variable [∀ Y : Scheme.{u}, HasWeakSheafify Y.smallEtaleTopology (ModuleCat.{w} Λ)]
variable [∀ (Y : Scheme.{u}) (U : Y.Etale),
  HasWeakSheafify (Y.smallEtaleTopology.over U) (ModuleCat.{w} Λ)]
variable [∀ (Y : Scheme.{u}) (f : Y ⟶ X) (P : X.Etaleᵒᵖ ⥤ ModuleCat.{w} Λ),
  (Scheme.smallEtalePullback f).op.HasLeftKanExtension P]
variable [((X.smallEtaleTopology.W :
  MorphismProperty (X.Etaleᵒᵖ ⥤ ModuleCat.{w} Λ))).IsMonoidal]

end Modules
