/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Constructible
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.ExtensionByZero.FiniteSum
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Mathlib.CategoryTheory.Limits.Shapes.Kernels
public import Mathlib.RingTheory.Noetherian.Basic

/-!
# Presentation tools for constructible étale modules

This module re-exports constructible étale module sheaves and the setup for finite
sums of extensions by zero of constant sheaves. It also provides affine morphisms,
Noetherian coefficient rings, and categorical kernels and cokernels for formulating
presentations.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open AlgebraicGeometry
open AlgebraicGeometry.Scheme

universe u w

namespace CategoryTheory.Sheaf

noncomputable section

variable {X : Scheme.{u}} [CompactSpace X] [QuasiSeparatedSpace X]
variable {Λ : Type w} [Ring Λ] [IsNoetherianRing Λ]
variable [∀ Y : Scheme.{u}, HasWeakSheafify Y.smallEtaleTopology (ModuleCat.{w} Λ)]
variable [∀ (Y : Scheme.{u}) (U : Y.Etale),
  HasWeakSheafify (Y.smallEtaleTopology.over U) (ModuleCat.{w} Λ)]
variable [∀ (Y : Scheme.{u}) (f : Y ⟶ X) (P : X.Etaleᵒᵖ ⥤ ModuleCat.{w} Λ),
  (Scheme.smallEtalePullback f).op.HasLeftKanExtension P]
variable [HasFiniteCoproducts (Sheaf X.smallEtaleTopology (ModuleCat.{w} Λ))]
variable [∀ (n : ℕ) (F : Fin n → Sheaf X.smallEtaleTopology (ModuleCat.{w} Λ)),
  HasCoproduct F]
variable [HasCokernels (Sheaf X.smallEtaleTopology (ModuleCat.{w} Λ))]

end

end CategoryTheory.Sheaf
