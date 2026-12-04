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

/-!
# Change of universe for pro-étale cohomology

This module brings together fully faithful inclusions of bounded big pro-étale
sites and the comparison of derived sections for abelian sheaves. The comparison
is set up on the slice over an object and on the slice over its image under the
inclusion. Pointwise right Kan extension along the opposite slice functor
provides the setting for extending abelian presheaves to the larger site.
-/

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
