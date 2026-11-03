/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.KrullDimension.Basic
public import ReasLib.RingTheory.AdicCompletion.Branches.Comparison
import Mathlib.Tactic.CrossRefAttribute

/-!
# One-dimensional branches of a completion

A one-dimensional minimal branch of the completion of a Noetherian local ring is the radical of
the extension of a minimal prime from any chosen henselization.

@stack 0C2B
-/

@[expose] public section

noncomputable section

open IsLocalRing

universe u v

namespace IsHenselizationOf.Completion.Comparison

-- Proof strategy: lift the contraction of `q` through `minimalPrimeMap_surjective`; the
-- one-dimensional quotient hypothesis forces `q` to be the unique minimal prime over the
-- extended ideal, hence equal to its radical.

end IsHenselizationOf.Completion.Comparison
