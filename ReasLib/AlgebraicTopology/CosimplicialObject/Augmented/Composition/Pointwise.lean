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
# Pointwise evaluation of augmented cosimplicial objects

This leaf owns functorial pointwise evaluation for augmented cosimplicial objects valued in a
functor category.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.CosimplicialObject
open CategoryTheory.Functor

universe v₁ u₁ v₂ u₂

namespace CategoryTheory

variable {A : Type u₁} [Category.{v₁} A]
variable {B : Type u₂} [Category.{v₂} B]

namespace CosimplicialObject.Augmented

namespace Pointwise

variable (X : CosimplicialObject.Augmented (A ⥤ B))

/-- Evaluate a functor-valued augmented cosimplicial object at `a`. -/
@[stacks 0G5N "pointwise evaluation of an augmented cosimplicial functor"]
def obj (a : A) : CosimplicialObject.Augmented B where
  left := X.left.obj a
  right := X.right.flip.obj a
  hom := NatTrans.flipApp X.hom a

end Pointwise

end CosimplicialObject.Augmented

end CategoryTheory
