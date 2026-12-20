/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Cohomology.DirectImage
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.SectionsWithSupport
public import ReasLib.CategoryTheory.Sites.Cech.Sheaf
public import Mathlib.CategoryTheory.Abelian.RightDerived

/-!
# Abelian pushforward on the small étale site

`etaleAbelianPushforward` is the direct image induced by base change of
étale schemes along a scheme morphism. This module also provides the
preadditive structure and zero morphisms induced by the abelian category
structure on small étale sheaves of abelian groups.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open AlgebraicGeometry
open Opposite

noncomputable section

universe w u

namespace AlgebraicGeometry.Scheme

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

/-- Direct image of abelian sheaves along the small étale pullback of `f`. -/
abbrev etaleAbelianPushforward :
    Sheaf X.smallEtaleTopology AddCommGrpCat.{w} ⥤
      Sheaf Y.smallEtaleTopology AddCommGrpCat.{w} :=
  (smallEtalePullback f).sheafPushforwardContinuous AddCommGrpCat.{w}
    Y.smallEtaleTopology X.smallEtaleTopology

variable [HasSheafify X.smallEtaleTopology AddCommGrpCat.{u}]
variable [HasSheafify Y.smallEtaleTopology AddCommGrpCat.{u}]
variable (I : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) [Injective I]
variable (V : Y.Etale)

/-- Preadditive structure on small-étale abelian sheaves induced by `Abelian`. -/
instance sheafSmallEtale_preadditive (S : Scheme.{u})
    [Abelian (Sheaf S.smallEtaleTopology AddCommGrpCat.{u})] :
    Preadditive (Sheaf S.smallEtaleTopology AddCommGrpCat.{u}) :=
  Abelian.toPreadditive

/-- Zero morphisms on small-étale abelian sheaves induced by the preadditive structure. -/
instance sheafSmallEtale_hasZeroMorphisms (S : Scheme.{u})
    [Abelian (Sheaf S.smallEtaleTopology AddCommGrpCat.{u})] :
    HasZeroMorphisms (Sheaf S.smallEtaleTopology AddCommGrpCat.{u}) :=
  Preadditive.preadditiveHasZeroMorphisms

variable {Z : Scheme.{u}} (g : Y ⟶ Z)
variable [HasSheafify Z.smallEtaleTopology AddCommGrpCat.{u}]

end AlgebraicGeometry.Scheme

namespace AlgebraicGeometry.Scheme.Etale

end AlgebraicGeometry.Scheme.Etale
