/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicTopology.SimplicialObject.Basic
public import ReasLib.CategoryTheory.Limits.FormalCoproduct.Objects

/-!
# Degreewise object membership for formal coproducts

This leaf extends formal-coproduct object membership to simplicial formal coproducts without
introducing site or topology assumptions.
-/

@[expose] public section

universe w v u

namespace CategoryTheory
namespace Limits
namespace FormalCoproduct

variable {C : Type u} [Category.{v} C]

/-- A simplicial formal coproduct lies degreewise in `B` when every ordinary simplicial degree
has all component objects in `B`. -/
def degreewiseObjectsIn (K : SimplicialObject (FormalCoproduct.{w} C)) (B : Set C) : Prop :=
  ∀ n : ℕ, objectsIn (K.obj (Opposite.op <| SimplexCategory.mk n)) B

namespace DegreewiseObjectsIn

end DegreewiseObjectsIn
end FormalCoproduct
end Limits
end CategoryTheory
