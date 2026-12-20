/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.AlgebraicTopology.SimplicialObject.Copower.Functor.Object
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Copowers of constant simplicial objects

For a fixed simplicial set, copower restricts to a functor from the ambient category through the
constant simplicial-object functor.
-/

@[expose] public section

open CategoryTheory
open scoped Simplicial

noncomputable section

universe w v u

namespace CategoryTheory.SimplicialObject

variable {C : Type u} [Category.{v} C]
variable (U : SSet.{w})
variable [HasConstCopowers U C]

/-- The copower morphism induced by a morphism between constant simplicial objects. -/
@[stacks 017J "constant-object copower morphism"]
def copower.constFunctor.mapHom {X Y : C} (f : X ⟶ Y) :
    copower U ((const C).obj X) ⟶ copower U ((const C).obj Y) :=
  copower.hom U ((const C).map f)

end CategoryTheory.SimplicialObject
