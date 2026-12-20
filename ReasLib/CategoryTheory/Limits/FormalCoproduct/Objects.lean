/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.CategoryTheory.Limits.FormalCoproduct.Over

/-!
# Object membership for formal coproducts

This leaf owns predicates saying that every component of an ordinary or fixed-target formal
coproduct belongs to a designated collection of objects. It has no site-theoretic dependency.
-/

@[expose] public section

universe w v u v' u'

namespace CategoryTheory
namespace Limits
namespace FormalCoproduct

variable {C : Type u} [Category.{v} C] {U : C}

/-- A formal coproduct lies in `B` when every one of its component objects belongs to `B`. -/
def objectsIn (K : FormalCoproduct.{w} C) (B : Set C) : Prop :=
  ∀ i : K.I, K.obj i ∈ B

namespace Over

/-- A fixed-target formal coproduct lies in `B` when every source object of one of its arrows
belongs to `B`. -/
def objectsIn (K : FormalCoproduct.{w} (CategoryTheory.Over U)) (B : Set C) : Prop :=
  ∀ i : K.I, (K.obj i).left ∈ B

end Over

end FormalCoproduct
end Limits
end CategoryTheory
