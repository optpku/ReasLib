/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.Sites.Point.Map
public import Mathlib.CategoryTheory.Sites.Point.Over

/-!
# Points over a localized site point

This module gives the isomorphism-class formulation of the relation between a
point of a slice site and its image in the ambient site.  It deliberately does
not choose a lying-over isomorphism: that coherent datum belongs to an
iso-comma/groupoid refinement rather than to the reusable proposition-level
API here.
-/

@[expose] public section

open CategoryTheory

universe u v w

namespace CategoryTheory.GrothendieckTopology.Point.Over

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [LocallySmall.{w} C]

/-- A point of the slice site lies over `p` when its image under the slice forgetful functor is
isomorphic to `p`.  This is the invariant, isomorphism-class relation; it does not retain a chosen
comparison isomorphism. -/
def LiesOver (p : Point.{w} J) {U : C} (q : Point.{w} (J.over U)) : Prop :=
  IsIsomorphic (q.map (Over.forget U) J) p

end CategoryTheory.GrothendieckTopology.Point.Over
