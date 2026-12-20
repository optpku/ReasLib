/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.GroupoidScheme.Action.Category
public import ReasLib.AlgebraicGeometry.Scheme.PreRelation.Hom
import ReasLib.AlgebraicGeometry.GroupoidScheme.Inversion
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Pullbacks

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.GroupoidScheme.CartesianOver

/-!
# Comparison between cartesian groupoid schemes and actions

This module supplies the concrete equivalence between cartesian groupoid schemes over a fixed
groupoid scheme and schemes over the object scheme equipped with a compatible action.
-/

/-- The object of `Over S` underlying the arrow scheme of the transformation groupoid. -/
noncomputable abbrev actionArrowObj {S : Scheme.{u}} {G : GroupoidScheme S}
    (A : GroupoidScheme.Action G) : Over S :=
  ((Over.pullback G.t).obj (GroupoidScheme.Action.obj A)).left

/-- The arrow projection of the action groupoid. -/
noncomputable def actionArrow {S : Scheme.{u}} {G : GroupoidScheme S}
    (A : GroupoidScheme.Action G) :
    ((Over.pullback G.t).obj (GroupoidScheme.Action.obj A)).left ⟶ G.R :=
  Limits.pullback.snd (GroupoidScheme.Action.obj A).hom G.t

/-- The target map of the action groupoid. -/
noncomputable def actionTarget {S : Scheme.{u}} {G : GroupoidScheme S}
    (A : GroupoidScheme.Action G) :
    ((Over.pullback G.t).obj (GroupoidScheme.Action.obj A)).left ⟶
      (GroupoidScheme.Action.obj A).left :=
  Limits.pullback.fst (GroupoidScheme.Action.obj A).hom G.t

/-- The source map of the action groupoid. -/
noncomputable def actionSource {S : Scheme.{u}} {G : GroupoidScheme S}
    (A : GroupoidScheme.Action G) :
    ((Over.pullback G.t).obj (GroupoidScheme.Action.obj A)).left ⟶
      (GroupoidScheme.Action.obj A).left :=
  (GroupoidScheme.Action.iso A).hom.left ≫
    Limits.pullback.fst (GroupoidScheme.Action.obj A).hom G.s

end AlgebraicGeometry.GroupoidScheme.CartesianOver
