/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.CategoryTheory.Limits.Shapes.Diagonal

/-!
# Graph morphisms into pullbacks

The graph construction belongs to category theory: schemes only contribute
geometric properties of the resulting morphism.
-/

@[expose] public section

noncomputable section

open CategoryTheory

universe u v

namespace CategoryTheory.Limits

variable {C : Type u} [Category.{v} C]

/-- The graph of `g : X ⟶ Y` over `S`, with codomain `X ×_S Y`. -/
@[stacks 01KS]
def pullback.graph {X Y S : C} (x : X ⟶ S) (y : Y ⟶ S) (g : X ⟶ Y)
    (hg : g ≫ y = x) [HasPullback x y] :
    X ⟶ pullback x y :=
  pullback.lift (𝟙 X) g ((Category.id_comp x).trans hg.symm)

/-- The map from `X ×_S Y` to `Y ×_S Y` whose pullback of the diagonal is the graph of `g`. -/
@[stacks 01KS "graph base-change map"]
def pullback.graphBaseChangeMap {X Y S : C} (x : X ⟶ S) (y : Y ⟶ S)
    (g : X ⟶ Y) (hg : g ≫ y = x) [HasPullback x y] [HasPullback y y] :
    pullback x y ⟶ pullback y y :=
  pullback.map x y y y g (𝟙 Y) (𝟙 S)
    ((Category.comp_id x).trans hg.symm)
    ((Category.comp_id y).trans (Category.id_comp y).symm)

end CategoryTheory.Limits

namespace CategoryTheory.Over

open Limits

variable {C : Type u} [Category.{v} C] {S : C}
variable {X Y : CategoryTheory.Over S}

/-- The graph of a morphism in a slice category, as the underlying map to the chosen pullback. -/
@[stacks 01KS "graph of a slice morphism"]
noncomputable abbrev graph (g : X ⟶ Y) [HasPullback X.hom Y.hom] :
    X.left ⟶ Limits.pullback X.hom Y.hom :=
  Limits.pullback.graph X.hom Y.hom g.left (CategoryTheory.Over.w g)

/-- The map between the two chosen pullbacks that exhibits a slice graph as a base change of the
target diagonal. -/
noncomputable abbrev graphBaseChangeMap (g : X ⟶ Y)
    [HasPullback X.hom Y.hom] [HasPullback Y.hom Y.hom] :
    Limits.pullback X.hom Y.hom ⟶ Limits.pullback Y.hom Y.hom :=
  Limits.pullback.graphBaseChangeMap X.hom Y.hom g.left (CategoryTheory.Over.w g)

end CategoryTheory.Over
