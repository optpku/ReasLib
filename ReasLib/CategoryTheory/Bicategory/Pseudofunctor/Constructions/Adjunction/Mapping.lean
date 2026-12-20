/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

import Mathlib.Tactic.CrossRefAttribute
public import Mathlib.CategoryTheory.Bicategory.Adjunction.Adj

/-!
# Mapping bicategorical adjunctions

The explicit object, `1`-morphism, `2`-morphism, and comparison data induced
by a pseudofunctor on bicategories of adjunctions.
-/

@[expose] public section

open scoped CategoryTheory.Bicategory

universe w v u

namespace CategoryTheory

open Bicategory
namespace Pseudofunctor

universe wC vC uC wD vD uD

variable {B : Type u} [Bicategory.{w, v} B]
variable {C : Type uC} [Bicategory.{wC, vC} C]

section MapAdjunctionsBasic

/-- The object of `Adj C` obtained by applying `F` to the object underlying an object of
`Adj B`. -/
@[stacks 0040 "object action on mapped bicategorical adjunctions"]
def mapAdj.object (F : B ⥤ᵖ C) (a : Bicategory.Adj B) :
    Bicategory.Adj C :=
  ⟨F.obj a.obj⟩

/-- Map an adjunction through a pseudofunctor, regarded as a `1`-morphism between objects of
the adjunction bicategory. -/
@[stacks 0040 "morphism action on mapped bicategorical adjunctions"]
def mapAdj.hom (F : B ⥤ᵖ C) {a b : Bicategory.Adj B}
    (f : a ⟶ b) : mapAdj.object F a ⟶ mapAdj.object F b :=
  ⟨F.mapAdjunction f.adj⟩

end MapAdjunctionsBasic

end Pseudofunctor

end CategoryTheory
