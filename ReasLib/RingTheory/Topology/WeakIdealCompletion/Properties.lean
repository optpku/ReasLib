/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Topology.WeakIdealCompletion
public import ReasLib.RingTheory.Topology.CountablyIndexed
public import ReasLib.RingTheory.Topology.Adic.Weakly
public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.RingTheory.Noetherian.Defs

/-!
# Preservation properties of weak-ideal completion
-/

@[expose] public section

universe u

namespace TopologicalRing.weakIdealCompletion

variable {A A' : Type u}
variable [CommRing A] [TopologicalSpace A] [CommRing A'] [Algebra A A']

end TopologicalRing.weakIdealCompletion
