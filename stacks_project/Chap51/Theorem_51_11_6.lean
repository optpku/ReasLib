/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.LocalCohomology.FormalFibers
import StacksCheckRecall

@[expose] public section

open CategoryTheory
open scoped ENat

universe u

namespace Module.LocalCohomology

/- Theorem 51.11.6 (1): if `A` is universally catenary and the formal fibers of
all its local rings are Cohen--Macaulay, then the local cohomology of a finite
`A`-module supported on `V(I)` is finite in every degree below its natural cutoff. -/

/- Theorem 51.11.6 (2): under the same universal-catenarity and Cohen--Macaulay
formal-fiber assumptions, local cohomology supported on `V(I)` is not finite in
the natural degree realizing the cutoff. -/

end Module.LocalCohomology
