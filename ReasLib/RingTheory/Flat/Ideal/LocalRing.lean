/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Module.SpanRankOperations
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.Ideal.Span

@[expose] public section

universe u

namespace IsLocalRing

variable {A : Type u} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]

end IsLocalRing
