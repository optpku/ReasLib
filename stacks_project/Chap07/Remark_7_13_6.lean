/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Sites.Precoverage.QuasiContinuous
public import StacksCheckRecall.CommandCrossRef

/-!
# Remark 7.13.6

Quasi-continuity belongs to selected precoverages, so its reusable owner is
`CategoryTheory.Functor.Precoverage.IsQuasiContinuous` rather than a saturated
topology-level wrapper.
-/

@[expose] public section

/- Remark 7.13.6 (00WZ): a quasi-continuous functor sends selected covers to
tautologically equivalent selected covers and preserves the relevant pullback
comparisons; it consequently induces continuity for generated topologies. -/
@[stacks 00WZ "definition"] #check @CategoryTheory.Functor.Precoverage.IsQuasiContinuous

