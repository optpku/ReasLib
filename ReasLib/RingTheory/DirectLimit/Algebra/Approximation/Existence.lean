/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.DirectLimit.Algebra.Approximation.BaseChange.Bijective
public import ReasLib.RingTheory.DirectLimit.Algebra.Approximation.Finite
public import Mathlib.RingTheory.RingHom.FinitePresentation
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Existence of directed algebra approximations

This leaf contains the producer theorems for the canonical finite-type
approximation owner. Property refinements such as bijective stage base change
are stated separately, so module and property-specific consumers can start
from the least structure they need.

The producers use `max u v` for the index and both stage-ring universes,
large enough to carry an approximation of the given source and target rings.
-/

@[expose] public section

universe u v

namespace Ring.DirectLimit.Algebra.Approximation.FiniteType

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S]

end Ring.DirectLimit.Algebra.Approximation.FiniteType
