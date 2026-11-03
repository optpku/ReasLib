/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Topology.Catenary.TwistedFlags
import StacksCheckRecall

/-!
# Exercise 111.18.5

A finite sober catenary space with no integer dimension function, realized by
the twisted two-flag Alexandrov space `TwistedFlags.Point`. Its unit drops along
`eta ⤳ p` and `eta ⤳ a ⤳ q` force `δ p = δ q + 1`, while the two branches through
`xi` force `δ p = δ q`, so no dimension function can exist.
-/

@[expose] public section

open TopologicalSpace

/- Exercise 111.18.5 (1): the constructed space has no integer dimension function. -/

/- Exercise 111.18.5 (2): the constructed space is finite. -/
@[stacks 0CT6] #check (TwistedFlags.instFintypePoint : Fintype TwistedFlags.Point)

/- Exercise 111.18.5 (3): the constructed space is sober. -/

/- Exercise 111.18.5 (4): the constructed space is catenary. -/

/- The source definition is equivalent to the interpolating-gap formulation. -/

