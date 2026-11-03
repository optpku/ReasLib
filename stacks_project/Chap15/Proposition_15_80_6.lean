/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.Perfect.StrongGenerator
import StacksCheckRecall

/-!
# Proposition 15.80.6 (0FXM)

@stack 0FXM
-/

@[expose] public section

open CategoryTheory

/- Proposition 15.80.6 (0FXM): regular finite-dimensional rings are exactly those whose perfect
derived category has a strong generator, equivalently the canonical generator `R[0]` is strong. -/

#check @PerfectDerived

