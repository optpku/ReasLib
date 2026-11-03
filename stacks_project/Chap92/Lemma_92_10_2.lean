/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.CotangentComplex.Frobenius
import StacksCheckRecall

/-!
# Frobenius functoriality of the cotangent complex

In characteristic `p`, the Section 92.6 map of `L_{B/A}` induced by the Frobenius
endomorphisms of `A` and `B` is chain-homotopic to zero.
-/

@[expose] public section

open HomologicalComplex

universe u

/- Lemma 92.10.2. -/

