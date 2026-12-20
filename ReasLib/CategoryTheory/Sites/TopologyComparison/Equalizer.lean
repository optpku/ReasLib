/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.CategoryTheory.Sites.TopologyComparison.Situation
public import ReasLib.CategoryTheory.Sites.Cohomology.Objectwise
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Basic
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Equalizer descent for topology-comparison cohomology

The base-change object below packages the pullback along a morphism in the comparison situation.
This keeps the source-facing equalizer statement independent of a global pullback instance on the
ambient category.
-/

open CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.GrothendieckTopology

noncomputable section

universe u v

namespace CategoryTheory.GrothendieckTopology.TopologyComparison

variable {C : Type u} [Category.{v} C]
variable {τ τ' : GrothendieckTopology C}
variable {P : MorphismProperty C}
variable {A' : ∀ X : C,
  ObjectProperty (Sheaf (τ'.over X) AddCommGrpCat.{max u v})}

namespace Situation

/-- The pullback square in Over Y attached to f ∈ P and an object U → Y. -/
@[stacks 0EZD "situation base-change square"]
structure BaseChange
    (h : Situation τ τ' P A') {X Y : C} (f : X ⟶ Y) (hf : P f) (U : Over Y) where
  /-- The pullback object, regarded as an object over Y. -/
  obj : Over Y
  /-- The projection to f : X ⟶ Y. -/
  fst : obj ⟶ Over.mk f
  /-- The projection to U → Y. -/
  snd : obj ⟶ U
  /-- The underlying square is a pullback. -/
  isPullback : IsPullback fst.left snd.left f U.hom

namespace BaseChange

/-- The canonical base-change square obtained from the pullback axiom in Situation. -/
@[stacks 0EZD "canonical situation base-change square"]
noncomputable def canonical
    (h : Situation τ τ' P A') {X Y : C} (f : X ⟶ Y) (hf : P f) (U : Over Y) :
    BaseChange h f hf U :=
  -- The situation stores pullback existence as a field; these local certificates select the
  -- canonical pullback object without polluting global instance search.
  letI : P.HasPullbacks := h.hasPullbacks
  letI : HasPullback f U.hom :=
    MorphismProperty.HasPullbacks.hasPullback (P := P) U.hom hf
  { obj := Over.mk (pullback.fst f U.hom ≫ f)
    fst := Over.homMk (pullback.fst f U.hom)
    snd := Over.homMk (pullback.snd f U.hom) (pullback.condition.symm)
    isPullback := IsPullback.of_hasPullback f U.hom }

end BaseChange

end Situation

namespace Cohomology

variable [∀ X : C, HasSheafify (τ'.over X) AddCommGrpCat.{max u v}]
variable [∀ X : C,
  HasInjectiveResolutions (Sheaf (τ'.over X) AddCommGrpCat.{max u v})]
variable [∀ {X Y : C} (f : X ⟶ Y),
  Functor.Additive
    ((Over.map f).sheafPushforwardCocontinuous AddCommGrpCat.{max u v}
      (τ'.over X) (τ'.over Y))]
variable [∀ X : C,
  HasExt.{max u v} (Sheaf (τ'.over X) AddCommGrpCat.{max u v})]

end Cohomology

end CategoryTheory.GrothendieckTopology.TopologyComparison

end
