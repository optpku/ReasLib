/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.CategoryTheory.MorphismProperty.OverAdjunction
public import ReasLib.CategoryTheory.Limits.CategoricalPullback.CatCommSqOver

/-!
# Restriction from a pushout of schemes

For a span `X ← Z → Y` with a pushout and a morphism property `P` stable under
base change, `baseChangeSquare` compares the two ways to restrict an object over the
pushout to `Z`. The canonical isomorphism comes from composition of pullbacks and
commutativity of the pushout square.

The resulting functor `baseChange` sends an object with property `P` over the pushout
to its pullbacks over `X` and `Y`, together with their identification over `Z`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

noncomputable section

namespace AlgebraicGeometry.Scheme.Pushout

/-- The square of restricted base-change functors associated to a pushout span. -/
noncomputable def baseChangeSquare (P : MorphismProperty Scheme.{u})
    [P.IsStableUnderBaseChange] {Z X Y : Scheme.{u}} (i : Z ⟶ X) (j : Z ⟶ Y)
    [HasPushout i j] :
    CategoricalPullback.CatCommSqOver
      (MorphismProperty.Over.pullback P ⊤ i)
      (MorphismProperty.Over.pullback P ⊤ j) (P.Over ⊤ (pushout i j)) where
  fst := MorphismProperty.Over.pullback P ⊤ (pushout.inl i j)
  snd := MorphismProperty.Over.pullback P ⊤ (pushout.inr i j)
  iso := (MorphismProperty.Over.pullbackComp i (pushout.inl i j)).symm ≪≫
    MorphismProperty.Over.pullbackCongr
      (pushout.condition : i ≫ pushout.inl i j = j ≫ pushout.inr i j) ≪≫
    MorphismProperty.Over.pullbackComp j (pushout.inr i j)

/-- Restriction from objects over a pushout to compatible objects over its two components. -/
noncomputable def baseChange (P : MorphismProperty Scheme.{u})
    [P.IsStableUnderBaseChange] {Z X Y : Scheme.{u}} (i : Z ⟶ X) (j : Z ⟶ Y)
    [HasPushout i j] :
    P.Over ⊤ (pushout i j) ⥤
      CategoricalPullback (MorphismProperty.Over.pullback P ⊤ i)
        (MorphismProperty.Over.pullback P ⊤ j) :=
  (baseChangeSquare P i j).comparison

end AlgebraicGeometry.Scheme.Pushout
