/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.Sites.Pullback
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Proetale.SmallToBig
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.CategoryTheory.Adjunction.Additive
public import Mathlib.CategoryTheory.Sites.GlobalSections

/-!
# Abelian inverse image along pro-étale relocalization

Inverse image from the big pro-étale site to a small pro-étale site is
computed by precomposition with the relocalization functor.
-/

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.Scheme
open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.ProEt

variable {S T : Scheme.{u}} (f : T ⟶ S)

/-- Inverse image on abelian sheaves along pro-étale relocalization from the big
site over `S` to the small pro-étale site of `T`. -/
abbrev iInverseImage :
    Sheaf (proetaleTopology.over S) AddCommGrpCat.{u + 1} ⥤
      Sheaf (topology T) AddCommGrpCat.{u + 1} :=
  (SmallToBig.relocalizationFunctor f).sheafPushforwardContinuous
    AddCommGrpCat.{u + 1} (topology T) (proetaleTopology.over S)

/-- Inverse image on abelian sheaves is continuous sheaf pushforward along
pro-étale relocalization. -/
theorem iInverseImage_eq :
    iInverseImage f =
      (SmallToBig.relocalizationFunctor f).sheafPushforwardContinuous
        AddCommGrpCat.{u + 1} (topology T) (proetaleTopology.over S) := rfl

/-- Inverse image of an abelian sheaf evaluates on the same scheme viewed over
`S`. -/
theorem iInverseImage_obj_obj
    (F : Sheaf (proetaleTopology.over S) AddCommGrpCat.{u + 1}) (U : T.ProEt) :
    ((iInverseImage f).obj F).1.obj (Opposite.op U) =
      F.1.obj (Opposite.op ((SmallToBig.relocalizationFunctor f).obj U)) := rfl

end AlgebraicGeometry.Scheme.ProEt
