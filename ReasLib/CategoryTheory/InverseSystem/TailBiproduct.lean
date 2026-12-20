/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.CategoryTheory.Filtered.EssentiallyConstant.Limits
public import ReasLib.CategoryTheory.InverseSystem.EventualZero
public import Mathlib.CategoryTheory.Limits.FunctorCategory.BinaryBiproducts
public import Mathlib.CategoryTheory.Triangulated.Pretriangulated
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Tail Biproduct Decompositions of Preorder Inverse Systems

An inverse system can eventually split as a fixed summand and a complementary
tail whose transition maps eventually vanish. This leaf separates that concrete
tail presentation from the intrinsic essential-constancy predicate.
-/

open CategoryTheory.Limits

universe uI vI uD vD

namespace CategoryTheory

namespace PreorderInverseSystem

section

variable {I : Type uI} [Preorder I]
variable {D : Type uD} [Category.{vD} D] [HasZeroMorphisms D] [HasBinaryBiproducts D]

/-- A preorder-indexed inverse system has a tail biproduct decomposition if, after one stage, it
is naturally isomorphic to a constant summand and a complementary system with eventually zero
transition maps. -/
@[stacks 0G39]
def HasTailBiproductDecomposition (F : PreorderInverseSystem I D) : Prop :=
    ∃ i : I, ∃ A : D, ∃ Z : PreorderInverseSystem (Set.Ici i) D,
    ∃ _ : F.tail i ≅ (Functor.const (Set.Ici i)ᵒᵖ).obj A ⊞ Z,
      Transition.EventuallyZero Z

end

end PreorderInverseSystem

namespace IsCofiltered.IsEssentiallyConstant

section

variable {I : Type uI} [Preorder I]
variable {D : Type uD} [Category.{vD} D] [HasZeroObject D] [Preadditive D] [HasShift D ℤ]
  [∀ n : ℤ, Functor.Additive (shiftFunctor D n)] [Pretriangulated D]

end

end IsCofiltered.IsEssentiallyConstant

end CategoryTheory
