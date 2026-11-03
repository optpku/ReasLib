/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.UniversallyInjectiveIntegral

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open AlgebraicGeometry.Scheme.Etale.SmallToBig
open scoped MorphismOfTopoiIn

noncomputable section

universe u w

variable {X Y : Scheme.{u}} (f : X ⟶ Y)
variable [UniversallyInjective f] [IsIntegralHom f]

/- Lemma 59.44.5 -/

/- Lemma 59.44.5 (2) -/

/- Lemma 59.44.5 (3) -/

/- Lemma 59.44.5 (4) -/

variable [HasSheafify X.smallEtaleTopology AddCommGrpCat.{w}]
variable [HasSheafify Y.smallEtaleTopology AddCommGrpCat.{w}]
variable [∀ P : Y.Etaleᵒᵖ ⥤ AddCommGrpCat.{w},
  (Scheme.smallEtalePullback f).op.HasLeftKanExtension P]

/- Lemma 59.44.5 (5) -/

/- Lemma 59.44.5 (6) -/

/- Lemma 59.44.5 (7) -/

/- Lemma 59.44.5 (8) -/

/- Lemma 59.44.5 (9) -/

/- Lemma 59.44.5 (10) and (11) -/

/- Lemma 59.44.5 (12) -/

