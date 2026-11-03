/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Sites.Hypercovering.Cech.Cohomology
import StacksCheckRecall

/-!
# Lemma 25.5.2 compatibility

The Čech complex and cohomology of a fixed-target hypercovering are owned by
`ReasLib.CategoryTheory.Sites.Hypercovering.Cech.Cohomology`. This compatibility module retains the
chapter import path and source label.
-/

/-
Lemma 25.5.2: for an injective abelian sheaf, a fixed-target hypercovering has degree-zero
Čech cohomology isomorphic to its sections over the target and vanishing positive Čech
cohomology.
-/

/- Lemma 25.5.2 [stacks 01GW], positive-degree vanishing clause. -/

#check CategoryTheory.HypercoveringOf.Cech.sectionsFunctor

