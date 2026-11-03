/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.AdicCompletion.Branches
public import ReasLib.RingTheory.Henselian.Henselization.Completion
import Mathlib.Tactic.CrossRefAttribute

/-!
# Branch equality and minimal primes of a completion

The equality between the branch number of a Noetherian local ring and the number of minimal
primes of its completion is detected pointwise on minimal primes of a henselization.

@stack 0C29
-/

@[expose] public section

noncomputable section

open IsLocalRing

universe u v

namespace IsHenselizationOf.Completion.Comparison

-- Proof strategy: use the surjective minimal-prime comparison from `0C28`; equality of the
-- finite `encard` values is equivalent to singleton fibers, which are detected by primality of
-- the radical of the extended minimal prime.

end IsHenselizationOf.Completion.Comparison
