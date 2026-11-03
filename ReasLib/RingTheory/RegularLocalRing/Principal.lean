/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Regular.SMul
public import Mathlib.RingTheory.DiscreteValuationRing.TFAE
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Principal Regular Maximal Ideals

This leaf supplies the local-ring bridge from a regular generator of the
maximal ideal to a domain, and then reuses Mathlib's DVR TFAE for the
domain-known principal-maximal-ideal step.
-/

universe u

namespace IsLocalRing

end IsLocalRing

namespace IsSMulRegular

end IsSMulRegular
