/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import stacks_project.Chap71.Definition_71_6_6_Sum
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Divisor.EffectiveCartier.Sum.Effective

/-!
# Effectivity of sums of effective Cartier divisors

The product of two invertible quasi-coherent ideal sheaves remains invertible,
so the corresponding sum of effective Cartier divisors is again effective
Cartier.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace

noncomputable section

universe u

