/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.Points.Monomorphism
import StacksCheckRecall

/-!
# Monomorphisms induce injective maps of points

A monomorphism of algebraic stacks induces an injective map of sets of
points.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open scoped Bicategory

noncomputable section

universe u

/- Lemma 100.8.5: a monomorphism of algebraic stacks induces an injective map of
sets of points. -/

