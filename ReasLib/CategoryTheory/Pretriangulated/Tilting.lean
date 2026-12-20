/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.CategoryTheory.Preadditive.CompactObject
public import ReasLib.CategoryTheory.Pretriangulated.Generation.Orthogonal
public import Mathlib.Algebra.Algebra.Equiv
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Generic Tilting Objects

This leaf owns the intrinsic tilting-object predicate used by derived Morita statements.  It is
deliberately independent of a chosen enhancement, algebra model, or realization of a derived
category.  Ordinary and differential graded versions should expose thin aliases to this owner.
-/

@[expose] public section

noncomputable section

universe uR uE₁ uE₂ uC vC

open CategoryTheory
open CategoryTheory.Limits
open CategoryTheory.Pretriangulated

namespace CategoryTheory

/-- An object is self-orthogonal when every morphism to a nontrivial integer shift of itself
vanishes.  This is the shift-theoretic condition used independently inside tilting predicates. -/
@[stacks 09S8 "self-orthogonal object in a category with shifts"]
def IsSelfOrthogonal
    {C : Type uC} [Category.{vC, uC} C] [HasZeroMorphisms C] [HasShift C ℤ]
    (P : C) : Prop :=
  ∀ i : ℤ, i ≠ 0 → ∀ f : P ⟶ P⟦i⟧, f = 0

/-- A tilting object is compact, weakly generating, has no nonzero shifted self-morphisms, and has
the prescribed degree-zero endomorphism algebra.  The target algebra and the ambient category are
independent of one another, so this predicate can be reused for ordinary, DG, and enhanced
derived categories alike. -/
@[stacks 09S8 "generic tilting-object predicate"]
def IsTiltingFor {R : Type uR} [CommSemiring R]
    {E : Type uE₁} [Semiring E] [Algebra R E]
    {C : Type uC} [Category.{vC, uC} C] [Preadditive C]
    [Linear R C] [HasShift C ℤ] (P : C) : Prop :=
  IsCompactObject P ∧
    IsWeakGenerator P ∧
    IsSelfOrthogonal P ∧
    Nonempty (End P ≃ₐ[R] E)

end CategoryTheory
