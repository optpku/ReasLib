/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Constructible.AbelianPresentation

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open AlgebraicGeometry
open AlgebraicGeometry.Scheme

universe u

noncomputable section

variable {X : Scheme.{u}} [CompactSpace X] [QuasiSeparatedSpace X]
variable [∀ Y : Scheme.{u}, HasWeakSheafify Y.smallEtaleTopology AddCommGrpCat.{u + 1}]
variable [∀ (Y : Scheme.{u}) (f : Y ⟶ X) (P : X.Etaleᵒᵖ ⥤ AddCommGrpCat.{u + 1}),
  (Scheme.smallEtalePullback f).op.HasLeftKanExtension P]
variable [∀ (n : ℕ) (G : Fin n → Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}),
  HasCoproduct G]
variable [HasCokernels (Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1})]

/- Lemma 59.73.7 (1): constructible abelian étale sheaves are cokernels of maps between
finite `ZMod` extension-by-zero sums from quasi-compact and quasi-separated étale objects. -/

/- Lemma 59.73.7 (2): the same cokernel characterization holds with affine étale objects. -/

end
