/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Artinian.Defs
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.Depth
public import ReasLib.RingTheory.LocalRing.Kollar

/-!
# Kollar's local-ring criterion

This leaf owns the four-way local-ring alternative.  The exceptional branch is
the predicate from `ReasLib.RingTheory.LocalRing.Kollar`, while this file keeps
the criterion itself independent of chapter-facing proofs and imports.
-/

@[expose] public section

universe u

namespace IsLocalRing.Kollar

variable {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]

end IsLocalRing.Kollar
