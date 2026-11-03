/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Proetale.ChangeOfUniverse
public import ReasLib.CategoryTheory.Sites.Derived.SectionsComparison
public import ReasLib.CategoryTheory.Sites.FullyFaithful
public import Mathlib.CategoryTheory.IsomorphismClasses

@[expose] public section

noncomputable section

universe u w

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry.BigProetaleSite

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
variable (p : ℕ) (U : Over S)
variable (F' : Sheaf (Y.toGrothendieck.over (incl.obj S)) AddCommGrpCat.{w})

variable [HasInjectiveResolutions
  (Sheaf (X.toGrothendieck.over S) AddCommGrpCat.{w})]

end Cohomology

section Extension

variable [∀ P : (Over S)ᵒᵖ ⥤ AddCommGrpCat.{w},
  (Over.post (X := S) incl).op.HasPointwiseRightKanExtension P]

variable (F : Sheaf (X.toGrothendieck.over S) AddCommGrpCat.{w})

end Extension

end AlgebraicGeometry.BigProetaleSite
