/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Divisor.Order
public import stacks_project.Chap72.Lemma_72_6_3

/-!
# Order of vanishing of rational units along prime divisors

On a locally Noetherian integral algebraic space, the order of a rational unit
along a prime divisor is the length difference of principal quotients of the
henselian local ring at the generic point.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.AlgebraicSpace
open scoped nonZeroDivisors

universe u

