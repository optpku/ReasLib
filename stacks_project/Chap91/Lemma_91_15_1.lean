/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.SquareZeroExtension
import StacksCheckRecall

/-!
# Canonical obstruction for lifting a bounded-above derived module

The degree-two obstruction vanishes exactly when the object lifts across the square-zero
surjection. It is natural and is compatible with arbitrary ring base change.
-/

@[expose] public section

open CategoryTheory

universe u

/- Lemma 91.15.1. A square-zero surjection has a canonical degree-two obstruction
for every bounded-above derived module. -/

