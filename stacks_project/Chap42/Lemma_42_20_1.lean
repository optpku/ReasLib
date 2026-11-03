/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.CycleGroup.FlatPullback.Principal

@[expose] public section

open AlgebraicGeometry CategoryTheory TopologicalSpace

noncomputable section

universe u

/- Lemma 42.20.1: For a flat morphism of relative dimension `r` to an integral scheme,
flat pullback of a principal divisor is the multiplicity-weighted sum of the induced
principal divisors on the irreducible components of the source. -/

