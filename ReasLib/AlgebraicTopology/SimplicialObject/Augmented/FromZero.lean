/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.AlgebraicTopology.SimplicialObject.Augmentation
public import ReasLib.AlgebraicTopology.SimplicialObject.Evaluation.Zero
public import Mathlib.Tactic.CrossRefAttribute

/-!
@stack 0G5Q

# Maps from the zero simplex

The zero simplex is terminal in the simplex category.  Consequently a map into the zero simplex
determines a unique map from a constant simplicial object.  The named API here is deliberately
independent of any resolution or chapter-specific notation, and delegates its underlying
constant-diagram construction to `Limits.IsInitial.constTo`.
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

/-- The canonical map from the constant simplicial object on `Z` to `X` induced by `f`. -/
@[stacks 0G5Q "augmentation section from degree zero"]
def fromZero (X : SimplicialObject C) {Z : C} (f : Z ⟶ X _⦋0⦌) :
    (const C).obj Z ⟶ X :=
  SimplexCategory.isTerminalZero.op.constTo f

/-- Maps from the constant simplicial object on `Z` to `X` are equivalent to maps from `Z`
into the zero simplices of `X`. -/
@[stacks 0G5Q "constant-source map zero-simplex equivalence"]
def fromZero.homEquiv (X : SimplicialObject C) (Z : C) :
    ((const C).obj Z ⟶ X) ≃ (Z ⟶ X _⦋0⦌) :=
  evalZero.constHomEquiv Z X

end CategoryTheory.SimplicialObject
