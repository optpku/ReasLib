/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.CategoryTheory.Sites.Topos.Composition
public import Mathlib.CategoryTheory.Sites.Over
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Cocontinuous direct images on slice sites

Mathlib owns the canonical cocontinuity instance for `Over.post`.  This leaf
records the resulting direct-image square, whose presentation otherwise
requires repeated transport across the canonical slice triangle.
-/

@[expose] public section

open CategoryTheory

universe uC vC uD vD uA vA

namespace CategoryTheory.Functor

variable {C : Type uC} {D : Type uD}
variable [Category.{vC} C] [Category.{vD} D]
variable {J : GrothendieckTopology C} {K : GrothendieckTopology D}

end CategoryTheory.Functor

namespace CategoryTheory.GrothendieckTopology

variable {C : Type uC} [Category.{vC} C] (J : GrothendieckTopology C)
variable [UnivLE.{max uC vC, uA}]

/-- Direct image along two successive changes of slice base agrees canonically with direct
image along their composite. -/
noncomputable def overMapPushforwardCompIso {U V W : C}
    (f : U ⟶ V) (g : V ⟶ W) :
    (Over.map f).sheafPushforwardCocontinuous (Type uA) (J.over U) (J.over V) ⋙
        (Over.map g).sheafPushforwardCocontinuous (Type uA) (J.over V) (J.over W) ≅
      (Over.map (f ≫ g)).sheafPushforwardCocontinuous
        (Type uA) (J.over U) (J.over W) :=
  Functor.sheafPushforwardCocontinuousComp'
    (J.over U) (J.over V) (J.over W)
    (Over.map f) (Over.map g) (Over.mapComp f g).symm

/-- Equal arrows induce canonically isomorphic direct images between the corresponding slice
topoi. -/
noncomputable def overMapPushforwardCongrIso {U V : C}
    {f g : U ⟶ V} (h : f = g) :
    (Over.map f).sheafPushforwardCocontinuous (Type uA) (J.over U) (J.over V) ≅
      (Over.map g).sheafPushforwardCocontinuous (Type uA) (J.over U) (J.over V) :=
  Functor.sheafPushforwardCocontinuousIso
    (J.over U) (J.over V) (Over.map f) (Over.mapCongr f g h)

end CategoryTheory.GrothendieckTopology

-- Both slice direct-image comparisons are canonical functor isomorphisms with no deferred
-- non-Prop payload.
