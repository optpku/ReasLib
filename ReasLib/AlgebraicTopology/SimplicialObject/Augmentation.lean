/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.AlgebraicTopology.SimplicialObject.Basic
public import Mathlib.Tactic.CrossRefAttribute

/-!
@stack 018H

# Augmentations from zero simplices

Reusable zero-simplex descriptions of morphisms from a simplicial object to a constant
simplicial object.  The canonical API is owned by
`CategoryTheory.SimplicialObject.Augmentation`.
-/

@[expose] public section

open Opposite
open CategoryTheory
open CategoryTheory.SimplicialObject
open SimplexCategory
open scoped Simplicial

universe u v

namespace CategoryTheory.SimplicialObject

variable {C : Type u} [Category.{v} C]

namespace Augmentation

/-- Bundle a natural transformation to a constant simplicial object as an augmented simplicial
object.  This transparent bridge lets fixed-augmentation APIs reuse the canonical bundled
owner without casts or additional instances. -/
@[stacks 018H "bundling an augmentation"]
abbrev toAugmented {U : SimplicialObject C} {X : C}
    (epsilon : U ⟶ (const C).obj X) : SimplicialObject.Augmented C where
  left := U
  right := X
  hom := epsilon

/-- The type of degree-zero maps satisfying the two-face compatibility relation for `U` and `X`. -/
@[stacks 018H "compatible augmentation zero-simplex data"]
abbrev Compatible (U : SimplicialObject C) (X : C) :=
  { epsilonZero : U _⦋0⦌ ⟶ X //
      U.δ 0 ≫ epsilonZero = U.δ 1 ≫ epsilonZero }

namespace Compatible

end Compatible

end Augmentation

end CategoryTheory.SimplicialObject
