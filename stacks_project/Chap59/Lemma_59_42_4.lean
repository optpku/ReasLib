/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.PropertyA
import StacksCheckRecall

@[expose] public section

open CategoryTheory AlgebraicGeometry

noncomputable section

universe u w

variable {X Y : Scheme.{u}} (f : X ⟶ Y)
variable [HasSheafify X.smallEtaleTopology AddCommGrpCat.{w}]
variable [HasSheafify Y.smallEtaleTopology AddCommGrpCat.{w}]
variable [∀ P : Y.Etaleᵒᵖ ⥤ AddCommGrpCat.{w},
  (Scheme.smallEtalePullback f).op.HasLeftKanExtension P]

/- Lemma 59.42.4 (1): for an integral or separated locally quasi-finite morphism,
the small abelian direct-image counit is epic on every sheaf. -/

/- Lemma 59.42.4 (2): for an integral or separated locally quasi-finite morphism,
the small abelian direct image is faithful. -/

/- Lemma 59.42.4 (3): for an integral or separated locally quasi-finite morphism,
the small abelian direct image reflects monomorphisms. -/

/- Lemma 59.42.4 (4): for an integral or separated locally quasi-finite morphism,
the small abelian direct image reflects epimorphisms. -/

