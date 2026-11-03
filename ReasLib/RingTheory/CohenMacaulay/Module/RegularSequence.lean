/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.CohenMacaulay.Module.Quotient
public import ReasLib.RingTheory.Depth.RegularSequence

/-!
# Regular-sequence extensions for Cohen--Macaulay modules

The canonical API is phrased with `Module.supportDim` and `moduleDepth`; a
natural-number dimension presentation is exposed separately as a thin
source-facing bridge.  This keeps downstream arguments independent of an
arbitrary choice of `d`.
-/

@[expose] public section

open RingTheory Sequence IsLocalRing
open scoped ENat Pointwise

universe u v

namespace Module.CohenMacaulay

variable {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
variable {M : Type v} [AddCommGroup M] [Module R M]

end Module.CohenMacaulay
