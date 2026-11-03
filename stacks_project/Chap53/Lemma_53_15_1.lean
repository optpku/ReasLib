/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.FieldTheory.IsAlgClosed.TwoSubalgebras
import StacksCheckRecall

@[expose] public section

universe u v

/- Lemma 53.15.1: if a commutative algebra `A` over an algebraically closed field `k`
has exactly two `k`-subalgebras, then `A` is `k`-algebra equivalent to either `k × k`
or the dual numbers `DualNumber k`. Thus the source equalities are understood up to
`k`-algebra equivalence. -/

