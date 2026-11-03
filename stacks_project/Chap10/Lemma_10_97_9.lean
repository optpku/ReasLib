/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.AdicCompletion.Exactness.ShortComplex.Projective
import StacksCheckRecall

/-!
@stack 05D3

# Splitting completed short exact sequences

The reusable short-complex splitting and map-level section are owned by
`AdicCompletion`.  This source file only recalls the two interfaces.
-/

@[expose] public section

/- Lemma 10.97.9: completing a short exact sequence with flat cokernel and
projective closed fiber yields a split short complex. -/

/- The map-level companion produces a section of a completed surjection. -/

