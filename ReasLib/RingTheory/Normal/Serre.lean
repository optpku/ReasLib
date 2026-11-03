/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.CohenMacaulay.SerreCondition
public import ReasLib.RingTheory.Normal.Local
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Normal Rings and Serre's Criterion

This leaf owns the Noetherian Serre criterion for normality.  The normal-ring owner and the
parameterized Serre conditions remain separate, so downstream code can use either the canonical
instances or the source-facing equivalence.
-/

@[expose] public section

universe u

variable {R : Type u} [CommRing R]

namespace IsNormalRing

end IsNormalRing
