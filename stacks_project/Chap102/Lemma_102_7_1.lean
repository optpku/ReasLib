/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.ClosedSubset.Approximation
import StacksCheckRecall

/-!
# Affine finite-presentation approximation of closed subsets

A closed subset of an affine base change of a quasi-compact algebraic stack
admits an affine finite-presentation approximation avoiding a chosen base point.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Bicategory
open AlgebraicGeometry.AlgebraicStack
open scoped Bicategory

universe u

/- Lemma 102.7.1: A closed subset avoiding a base point admits an affine
finite-presentation approximation on an open neighbourhood of that point. -/

