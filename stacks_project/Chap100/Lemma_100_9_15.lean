/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.Substack.QuasiCompact
import StacksCheckRecall

/-!
# Finite subcover of a quasi-compact open substack

A quasi-compact open substack contained in a union of open substacks is
already contained in the union of a finite subfamily.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u v

/- Lemma 100.9.15: A quasi-compact open substack covered by a family of open
substacks is covered by a finite subfamily. -/

