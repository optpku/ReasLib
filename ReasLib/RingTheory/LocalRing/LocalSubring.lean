/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.LocalRing.LocalSubring

/-!
# Local subrings and domination

This module re-exports Mathlib's local subrings of a commutative ring and
their domination order. A larger local subring dominates a smaller one when
its maximal ideal contracts to the maximal ideal of the smaller one. The
exports include the realization of a subring of a field localized at a prime
as a local subring of the same field.
-/

@[expose] public section

universe u

namespace LocalSubring

end LocalSubring
