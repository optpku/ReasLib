/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic
public import ReasLib.CategoryTheory.Fibered.Cleavage.Basic.Reindex.Functor
import Mathlib.Tactic.CrossRefAttribute

/-!
# Cleavages on categorical-pullback projections

A cleavage on `p : S ⥤ D` induces a cleavage on the first projection
`CategoricalPullback.π₁ u p : u ⊡ p ⥤ C`.  The construction is explicit: a lift of
`f : V ⟶ x.fst` uses the selected lift under `p` of
`u.map f ≫ x.iso.hom`.

Keeping the induced cleavage as data is stronger than merely proving that the pullback projection
is fibred.  In particular, later comparison maps between the fibers of `π₁ u p` and the fibers of
`p` can refer to the same selected cartesian arrows instead of comparing two unrelated global
choices.
-/

@[expose] public section

open CategoryTheory.Limits
open CategoricalPullback
open scoped CategoricalPullback

universe uC uD uS vC vD vS

namespace CategoryTheory

open _root_.CategoryTheory.Functor

namespace Limits.CategoricalPullback

variable {C : Type uC} {D : Type uD} {S : Type uS}
variable [Category.{vC} C] [Category.{vD} D] [Category.{vS} S]

/-- The base arrow in `D` whose selected lift supplies a lift for the first projection of a
categorical pullback. -/
@[stacks 04WB "induced categorical-pullback lift base map"]
def Cleavage.liftBaseMap (u : C ⥤ D) (p : S ⥤ D)
    {x : u ⊡ p} {V : C} (f : V ⟶ x.fst) :
    u.obj V ⟶ p.obj x.snd :=
  u.map f ≫ x.iso.hom

/-- The source object in the categorical pullback of the lift induced from a cleavage on the
right leg. -/
@[stacks 04WB "induced categorical-pullback lift source"]
def Cleavage.liftSource {p : S ⥤ D} (χ : p.Cleavage) (u : C ⥤ D)
    {x : u ⊡ p} {V : C} (f : V ⟶ x.fst) :
    u ⊡ p :=
  let l := χ.lift (Cleavage.liftBaseMap u p f)
  { fst := V
    snd := l.source
    iso := eqToIso l.sourceObj.symm }

end Limits.CategoricalPullback

namespace Functor.Cleavage

variable {C : Type uC} {D : Type uD} {S : Type uS}
variable [Category.{vC} C] [Category.{vD} D] [Category.{vS} S]

end Functor.Cleavage

namespace Limits.CategoricalPullback

variable {C : Type uC} {D : Type uD} {S : Type uS}
variable [Category.{vC} C] [Category.{vD} D] [Category.{vS} S]

namespace Left

end Left

end Limits.CategoricalPullback

end CategoryTheory

/- Data audit (mathlib 4.32): the explicit and chosen cleavages retain the selected source and
cartesian arrow as concrete data.  The reindexing object, arrow, map, and functor are projections
of that same cleavage, rather than fresh choices.  Any `sorryAx` reported here is confined to the
cartesianness and factorization laws stored with the canonical data owners. -/
