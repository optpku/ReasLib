/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Module.SpanRankOperations
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.LocalRing.Quotient

@[expose] public section

/-!
# Embedding Dimension of Local-Ring Quotients

This leaf records the elementary cotangent-space consequences of killing a
maximal-ideal element outside its square.  The statements are independent of
regular-locality; regular-local quotient consequences belong to
`RegularLocalRing.Quotient`.
-/

universe u

namespace IsLocalRing

variable {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]

end IsLocalRing
