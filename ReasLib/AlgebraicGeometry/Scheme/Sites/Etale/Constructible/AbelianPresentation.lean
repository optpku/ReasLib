/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Constructible
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.ExtensionByZero.FiniteZModSum
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Mathlib.CategoryTheory.Limits.Shapes.Kernels

/-!
# Presentation tools for constructible étale abelian sheaves

This module re-exports constructibility by finite locally closed stratifications and
the extension-by-zero setup for constant modular coefficients and finite sums.
It also brings affine morphisms and the categorical language of kernels and cokernels
into scope.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open AlgebraicGeometry
open AlgebraicGeometry.Scheme

universe u

namespace CategoryTheory.Sheaf

noncomputable section

variable {X : Scheme.{u}} [CompactSpace X] [QuasiSeparatedSpace X]
variable [∀ Y : Scheme.{u}, HasWeakSheafify Y.smallEtaleTopology AddCommGrpCat.{u + 1}]
variable [∀ (Y : Scheme.{u}) (f : Y ⟶ X) (P : X.Etaleᵒᵖ ⥤ AddCommGrpCat.{u + 1}),
  (Scheme.smallEtalePullback f).op.HasLeftKanExtension P]
variable [∀ (n : ℕ) (G : Fin n → Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}),
  HasCoproduct G]
variable [HasCokernels (Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1})]

end

end CategoryTheory.Sheaf
