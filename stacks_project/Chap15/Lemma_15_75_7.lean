/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.Perfect.Homology
import StacksCheckRecall

/-!
# Lemma 15.75.7

@stack 066U

The source bounded object is Mathlib's canonical `DerivedCategory.Bounded` object, and its
cohomology is read through the restricted bounded-derived cohomology functor.
-/

@[expose] public section

noncomputable section

open CategoryTheory

universe u

variable (R : Type u) [Ring R]

/- Lemma 15.75.7 (066U): perfect cohomology of a bounded object implies perfectness. -/

#check @ModuleCat.IsPerfect
