/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AffineTriangle.Picard
public import ReasLib.AlgebraicGeometry.Scheme.Module.Picard.Cohomology
import StacksCheckRecall

/-!
# Exercise 111.43.7

The affine triangle is an affine scheme with nontrivial Picard group, so
Zariski `H¹(X, -)` on abelian sheaves is not the zero functor.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

noncomputable section

/- Exercise 111.43.7 (1): the rational affine triangle is an affine scheme with
nontrivial Picard group. -/

/- Exercise 111.43.7 (2): degree-one cohomology on abelian sheaves is not the zero
functor for any scheme with nontrivial Picard group. -/

