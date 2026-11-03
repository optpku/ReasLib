/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Module.Torsion.FlatBaseChange
import StacksCheckRecall

/-!
# Lemma 15.22.4

@stack 0AXM
-/

universe u v w

open scoped TensorProduct

/- Lemma 15.22.4 (0AXM): a flat map of domains preserves torsion-freeness after tensor base
change. The library-facing tensor orientation is `R' ⊗[R] M`. -/

