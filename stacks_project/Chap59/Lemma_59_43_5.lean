/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.IntegralPushforward

@[expose] public section

open CategoryTheory AlgebraicGeometry

noncomputable section

universe u w

variable {X Y : Scheme.{u}} (f : X ⟶ Y) [IsIntegralHom f]
variable [HasSheafify X.smallEtaleTopology (Type (u + 1))]

/- Lemma 59.43.5 (1): for an integral morphism `f` (for example a finite morphism),
the small étale direct image `f_small,*` on sheaves of sets preserves surjections
(locally surjective morphisms). -/

variable [HasSheafify X.smallEtaleTopology AddCommGrpCat.{w}]
variable [HasSheafify Y.smallEtaleTopology AddCommGrpCat.{w}]
variable [∀ P : Y.Etaleᵒᵖ ⥤ AddCommGrpCat.{w},
  (Scheme.smallEtalePullback f).op.HasLeftKanExtension P]

/- Lemma 59.43.5 (2): for an integral morphism `f` (for example a finite morphism),
the small étale abelian direct image `f_small,*` preserves surjections. -/

/- Lemma 59.43.5 (3): for an integral morphism `f` (for example a finite morphism)
and any abelian sheaf `F` on `X` étale, the counit
`f_small^{-1} f_small,* F ⟶ F` is surjective. -/

/- Lemma 59.43.5 (4): for an integral morphism `f` (for example a finite morphism),
the small étale abelian direct image `f_small,*` is faithful. -/

/- Lemma 59.43.5 (5): for an integral morphism `f` (for example a finite morphism),
the small étale abelian direct image `f_small,*` reflects injections. -/

/- Lemma 59.43.5 (6): for an integral morphism `f` (for example a finite morphism),
the small étale abelian direct image `f_small,*` reflects surjections. -/

/- Lemma 59.43.5 (7): for an integral morphism `f` (for example a finite morphism),
the small étale abelian direct image `f_small,*` is exact. -/

