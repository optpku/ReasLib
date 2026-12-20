/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.CategoryTheory.Sites.Over
public import ReasLib.CategoryTheory.Sites.Topos.ContinuousRightAdjoint
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Adjunctions on slice sites

For `f : X ⟶ Y`, postcomposition `Over.map f` is cocontinuous and its pullback right adjoint is
continuous as soon as pullbacks along `f` exist.  Consequently the inverse image on sheaves is
left adjoint both to the continuous direct-image presentation along `Over.pullback f` and to the
canonically isomorphic cocontinuous presentation along `Over.map f`.
-/

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u v w t

namespace CategoryTheory.GrothendieckTopology

variable {C : Type u} [Category.{v} C]

/-- The inverse-image/cocontinuous-direct-image adjunction on sheaves over slice sites. -/
@[stacks 00XY "slice inverse-image/cocontinuous-direct-image adjunction"]
noncomputable def overMapCocontinuousAdjunction
    (J : GrothendieckTopology C) (A : Type (w + 1)) [Category.{w} A]
    {X Y : C} (f : X ⟶ Y)
    [∀ P : (Over X)ᵒᵖ ⥤ A, (Over.map f).op.HasPointwiseRightKanExtension P] :
    J.overMapPullback A f ⊣
      (Over.map f).sheafPushforwardCocontinuous A (J.over X) (J.over Y) :=
  (Over.map f).sheafAdjunctionCocontinuous A (J.over X) (J.over Y)

end CategoryTheory.GrothendieckTopology
