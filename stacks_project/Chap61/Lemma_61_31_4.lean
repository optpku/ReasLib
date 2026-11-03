/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Proetale.Cohomology.ChangeOfUniverse
import StacksCheckRecall

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open AlgebraicGeometry.BigProetaleSite

universe u w

variable {X Y : BigProetaleSite.{u}}
variable (incl : X.carrier ⥤ Y.carrier) (e : incl ⋙ Y.toScheme ≅ X.toScheme)
variable (S : X.carrier)

section Cohomology

variable [HasSheafify (X.toGrothendieck.over S) AddCommGrpCat.{w}]
variable [HasSheafify (Y.toGrothendieck.over (incl.obj S)) AddCommGrpCat.{w}]
variable [IsGrothendieckAbelian (Sheaf (X.toGrothendieck.over S) AddCommGrpCat.{w})]
variable [IsGrothendieckAbelian
  (Sheaf (Y.toGrothendieck.over (incl.obj S)) AddCommGrpCat.{w})]
variable [HasInjectiveResolutions
  (Sheaf (Y.toGrothendieck.over (incl.obj S)) AddCommGrpCat.{w})]
variable [HasInjectiveResolutions
  (Sheaf (X.toGrothendieck.over S) AddCommGrpCat.{w})]
variable (p : ℕ) (U : Over S)
variable (F' : Sheaf (Y.toGrothendieck.over (incl.obj S)) AddCommGrpCat.{w})

/- Lemma 61.31.4. Restricting an abelian sheaf along a bounded big pro-étale
slice inclusion preserves its derived sections, and every abelian sheaf on the
smaller slice is the restriction of its canonical extension. -/

end Cohomology

section Extension

variable [∀ P : (Over S)ᵒᵖ ⥤ AddCommGrpCat.{w},
  (Over.post (X := S) incl).op.HasPointwiseRightKanExtension P]

variable (F : Sheaf (X.toGrothendieck.over S) AddCommGrpCat.{w})

end Extension
