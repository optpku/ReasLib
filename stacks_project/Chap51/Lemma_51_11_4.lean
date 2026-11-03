/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.LocalCohomology.AdicCompletion
import StacksCheckRecall

@[expose] public section

open IsLocalRing
open scoped ENat

universe u v

namespace Module.LocalCohomology

/- Lemma 51.11.4 (1): completion at the maximal ideal cannot increase the
local-cohomology finiteness cutoff. -/

/- Lemma 51.11.4 (2): if every formal fiber satisfies `S_n`, the completed
local-cohomology finiteness cutoff is at least the minimum of `n + 1` and the
original cutoff. -/

end Module.LocalCohomology
