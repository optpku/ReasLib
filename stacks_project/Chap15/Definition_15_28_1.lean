/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Sequence.Koszul.Monoid
import StacksCheckRecall

/-!
# Definition 15.28.1

@stack 0622
-/

@[expose] public section

/-!
# The Koszul complex of a linear form

The reusable owner is the neutral Koszul support API; this chapter entry is retained as a
source-facing recall and compatibility import.
-/

/- Definition 15.28.1 (1): the underlying graded algebra is the exterior algebra, bundled by the
canonical commutative Koszul DGA owner. -/

/- Definition 15.28.1 (2): the differential is the unique graded derivation extending the given
linear form on degree-one generators. -/

