/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.AlgebraicTopology.SimplicialObject.Basic

/-!
# Pointwise evaluation of augmented simplicial functors

Functor-valued augmented simplicial objects and their morphisms can be evaluated functorially at
objects of the source category.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.SimplicialObject
open CategoryTheory.Functor

universe v₁ u₁ v₂ u₂

namespace CategoryTheory

variable {A : Type u₁} [Category.{v₁} A]
variable {B : Type u₂} [Category.{v₂} B]

namespace SimplicialObject.Augmented

namespace Pointwise

variable (X : SimplicialObject.Augmented (A ⥤ B))

/-- Evaluate a functor-valued augmented simplicial object at `a`. -/
@[stacks 0G5N "pointwise evaluation of an augmented simplicial functor"]
def obj (a : A) : SimplicialObject.Augmented B where
  left := X.left.flip.obj a
  right := X.right.obj a
  hom := NatTrans.flipApp X.hom a

end Pointwise

end SimplicialObject.Augmented

end CategoryTheory
