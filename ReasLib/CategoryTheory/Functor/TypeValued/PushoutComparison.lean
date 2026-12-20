/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
public import Mathlib.CategoryTheory.Limits.Types.Pullbacks

/-!
# The pushout comparison for a type-valued presheaf

A commutative square gives a canonical map from sections over its common target
to the pullback of the two restriction maps to its common source. It sends a
section to its two restrictions, whose agreement follows from commutativity of
the square. The construction applies to any commutative square, in particular
to a pushout square.
-/

@[expose] public section

open CategoryTheory.Limits Opposite

noncomputable section

universe u v w

namespace CategoryTheory.FunctorToTypes

variable {C : Type u} [Category.{v} C]

/-- The restriction map from a Type-valued presheaf on the vertex of a
commutative square to the pullback of its restrictions along the two legs. -/
def pushoutComparison (G : Cᵒᵖ ⥤ Type w)
    {Z Z' Y Y' : C} {i : Z ⟶ Z'} {g : Z ⟶ Y}
    {inl : Z' ⟶ Y'} {inr : Y ⟶ Y'} (h : i ≫ inl = g ≫ inr) :
    G.obj (op Y') ⟶ pullback (G.map g.op) (G.map i.op) :=
  pullback.lift (G.map inr.op) (G.map inl.op)
    (((G.map_comp inr.op g.op).symm.trans
        (congrArg G.map (congrArg (fun k ↦ k.op) h.symm))).trans
      (G.map_comp inl.op i.op))

end CategoryTheory.FunctorToTypes
