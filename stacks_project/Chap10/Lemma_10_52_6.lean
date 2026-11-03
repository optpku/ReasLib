/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Module.Length.ResidueField
import StacksCheckRecall

@[expose] public section

/-!
# Lemma 10.52.6

@stack 00IY

The owner predicate `Module.IsTorsionBySet R M m` packages the source
hypothesis `m • M = 0` and supplies the canonical residue-field module
structure. The first recall identifies those hypotheses; the remaining two
are the source conclusions without chapter-level aliases or public `letI`
plumbing.
-/

