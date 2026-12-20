/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.AlgebraicTopology.SimplicialObject.Basic
public import ReasLib.CategoryTheory.Functor.Const.Adjunction

/-!
# Evaluation of simplicial objects in degree zero

The zero simplex is terminal in `SimplexCategory`, hence initial in the indexing category of
simplicial objects.  This file owns degree-zero evaluation and the resulting specialization of
the constant-diagram adjunction.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open scoped Simplicial

universe u v

namespace CategoryTheory.SimplicialObject

variable {C : Type u} [Category.{v} C]

/-- Evaluation of a simplicial object in degree zero. -/
@[stacks 0182 "simplicial degree-zero evaluation"]
abbrev evalZero : SimplicialObject C ⥤ C :=
  (evaluation SimplexCategoryᵒᵖ C).obj (op ⦋0⦌)

/-- Maps from a constant simplicial object are classified by their degree-zero component. -/
@[stacks 0G5Q "constant simplicial object degree-zero Hom equivalence"]
def evalZero.constHomEquiv (Z : C) (X : SimplicialObject C) :
    ((const C).obj Z ⟶ X) ≃ (Z ⟶ X _⦋0⦌) :=
  SimplexCategory.isTerminalZero.op.constHomEquiv Z X

end CategoryTheory.SimplicialObject
