/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.Dimension
public import Mathlib.AlgebraicGeometry.ResidueField
public import Mathlib.Data.Int.ConditionallyCompleteOrder
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Mathlib.Order.WithBotTop
public import stacks_project.Chap66.Definition_66_9_2_Dimension
public import stacks_project.Chap67.Lemma_67_34_3_FiberDimension
public import stacks_project.Chap94.Definition_94_16_5_Presentation
public import stacks_project.Chap100.Definition_100_4_2_Points
public import stacks_project.Chap100.Lemma_100_11_3_LocallyNoetherian

/-!
# Dimension API compatibility checks

The dimension and point-comparison API is supplied by its mathematical owners.
The source-facing imports remain available to existing consumers.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicStack

#check (AlgebraicGeometry.AlgebraicStack.dimensionToEInt :
    ∀ (d : WithBot ℕ∞),
    EInt)

#check (AlgebraicGeometry.AlgebraicStack.dimensionToEInt_apply :
    ∀ (d : WithBot ℕ∞),
    dimensionToEInt d = WithBot.map (WithTop.map Int.ofNat) d)

#check (AlgebraicGeometry.AlgebraicStack.dimensionDiff :
    ∀ (a b : WithBot ℕ∞),
    EInt)

#check (AlgebraicGeometry.AlgebraicStack.dimensionDiff_nat :
    ∀ (n m : ℕ),
    dimensionDiff n m = ((n : ℤ) - (m : ℤ) : EInt))

end AlgebraicGeometry.AlgebraicStack
