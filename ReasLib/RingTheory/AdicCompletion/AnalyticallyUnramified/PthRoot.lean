/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.AdicCompletion.AnalyticallyUnramified.Nagata

@[expose] public section

/-!
# Descent of p-th roots from adic completions

@stack 09E2

This module records the p-th-root descent consequence of analytic
unramifiedness for local Nagata domains.
-/

universe u

open IsLocalRing

namespace NagataRing

variable {A : Type u} [CommRing A] [IsLocalRing A] [IsDomain A] [NagataRing A]
variable {p : ℕ} [Fact p.Prime] [CharP (FractionRing A) p]

end NagataRing
