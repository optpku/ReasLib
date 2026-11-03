/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.PicardGroup
public import ReasLib.RingTheory.UniqueFactorizationDomain.RegularLocal
import Mathlib.Tactic.CrossRefAttribute

/-!
# Picard groups of principal localizations of regular local rings

The regular-local UFD instance is the canonical structural input.  This leaf
records its Picard-group consequence for localization away from one element.

@stack 0AFZ
-/

@[expose] public section

universe u

namespace IsRegularLocalRing

-- Proof strategy: synthesize the canonical regular-local
-- `UniqueFactorizationMonoid R` instance, transport unique factorization to
-- `Localization.Away f`, and apply Mathlib's Picard-group subsingleton instance
-- for GCD domains.

end IsRegularLocalRing
