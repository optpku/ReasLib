/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.RingTheory.Invariant.FixedPoints

/-!
@stack 0BRF
-/

@[expose] public section

universe u v w

open Polynomial

/- Lemma 15.111.1 (current Stacks numbering: Lemma 15.112.1, tag `0BRF`):
if a finite group acts on a surjective equivariant map A ⟶ B, every fixed
element of B has a monic orbit polynomial over the fixed subring of A. -/

