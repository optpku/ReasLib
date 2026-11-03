/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Curve.Inclusion
import StacksCheckRecall

/-!
# Lemma 99.15.12

The 1-morphism (99.15.1.1) from the stack of curves to
`Spaces'_{fp, flat, proper}` is representable by open and closed immersions.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.AlgebraicSpace.Spaces
open AlgebraicGeometry.GroupScheme
open CategoryTheory.Limits
open FiberedCategoryOver
open scoped Bicategory

noncomputable section

universe u

/- Lemma 99.15.12: the canonical 1-morphism (99.15.1.1) from curves to
finitely presented, flat, proper families is representable by open and closed
immersions. -/

