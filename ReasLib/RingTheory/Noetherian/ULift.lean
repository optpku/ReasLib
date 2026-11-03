/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Ring.ULift
public import Mathlib.RingTheory.Noetherian.Basic
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Universe Lifts of Noetherian Rings

This leaf provides the canonical Noetherian-ring instance on a universe lift.
It is structural transport across `ULift.ringEquiv`, so it is reusable without
selecting any algebra or module structure.

@stack 0523
-/

universe u v

namespace ULift

end ULift
