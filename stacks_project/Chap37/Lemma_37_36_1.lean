/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Ideal.MinimalPrime.FilteredColimit
import StacksCheckRecall

@[expose] public section

open CategoryTheory Limits

universe u v

/- Lemma 37.36.1: for a filtered colimit of commutative rings with faithfully flat transition
maps, the extended-natural cardinality of the minimal-prime set is the supremum of the stage
cardinalities. -/

