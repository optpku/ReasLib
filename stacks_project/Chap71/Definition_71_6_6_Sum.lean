/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import stacks_project.Chap69.Lemma_69_13_2_IdealPower
public import stacks_project.Chap71.Definition_71_6_1_EffectiveCartier
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.IdealSubobject.Product
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Divisor.EffectiveCartier.Sum

/-!
# Sums of effective Cartier divisors on algebraic spaces

The product of two ideal subobjects of `𝒪_X` is the image of the ideal-sheaf
action. The sum of two effective Cartier divisors is the closed subspace cut
out by that product.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace

noncomputable section

universe u

