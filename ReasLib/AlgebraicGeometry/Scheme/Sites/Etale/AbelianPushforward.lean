/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Pullback
public import Mathlib.Algebra.Category.Grp.Basic

/-! # Direct image of abelian sheaves on small étale sites -/

@[expose] public section

open CategoryTheory

universe u v

namespace AlgebraicGeometry.Scheme.Etale

variable {X Y : Scheme.{u}}

/-- Direct image on the small étale site, for any universe of abelian groups. -/
noncomputable abbrev smallEtalePushforwardAb (f : X ⟶ Y) :
    Sheaf X.smallEtaleTopology AddCommGrpCat.{v} ⥤
      Sheaf Y.smallEtaleTopology AddCommGrpCat.{v} :=
  (Scheme.smallEtalePullback f).sheafPushforwardContinuous
    AddCommGrpCat.{v} Y.smallEtaleTopology X.smallEtaleTopology

/-- Direct image is induced by the continuous functor on the small étale sites. -/
theorem smallEtalePushforwardAb_eq (f : X ⟶ Y) :
    smallEtalePushforwardAb.{u, v} f =
      (Scheme.smallEtalePullback f).sheafPushforwardContinuous
        AddCommGrpCat.{v} Y.smallEtaleTopology X.smallEtaleTopology := rfl

end AlgebraicGeometry.Scheme.Etale
