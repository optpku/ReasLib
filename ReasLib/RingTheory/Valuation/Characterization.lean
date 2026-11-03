/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Valuation.ValuationSubring
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Characterizations of Valuation Rings

@stack 052K

This leaf contains source-facing bridges for the canonical `ValuationRing`
owner.  The local Bezout-domain criterion is mathlib's
`ValuationRing.iff_local_bezout_domain`; `IsBezout.isPrincipal_of_FG` exposes
the finitely-generated-ideal condition.
-/

@[expose] public section

universe u

namespace Subring

variable {K : Type u} [Field K]

end Subring
