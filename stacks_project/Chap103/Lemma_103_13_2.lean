/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.HigherDirectImage.FilteredColimit
import StacksCheckRecall

/-!
# Lemma 103.13.2

Filtered colimits of abelian sheaves commute with higher direct images along a
quasi-compact quasi-separated morphism of algebraic stacks, both in the fppf
topology and in the étale topology.
-/

@[expose] public section

open CategoryTheory Limits AlgebraicGeometry AlgebraicStack GroupoidsOver
open scoped Bicategory

noncomputable section

universe u

/- Lemma 103.13.2 (1): Filtered colimits commute with higher direct images
along a quasi-compact quasi-separated morphism of algebraic stacks in the fppf topology. -/

/- Lemma 103.13.2 (2): Filtered colimits commute with higher direct images
along a quasi-compact quasi-separated morphism of algebraic stacks in the étale topology. -/

