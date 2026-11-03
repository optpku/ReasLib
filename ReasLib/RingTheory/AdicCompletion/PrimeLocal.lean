/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module
public import Mathlib.RingTheory.AdicCompletion.Basic
public import ReasLib.RingTheory.Localization.AtPrime.Int

@[expose] public section
universe u
namespace IsAdicComplete
variable (p : ℕ) [Fact p.Prime] (A : Type u) [CommRing A]
variable [IsAdicComplete (Ideal.span {(p : A)}) A]

end IsAdicComplete
