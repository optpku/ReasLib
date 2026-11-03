/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Topology.Algebra.Ring.Ideal
public import ReasLib.RingTheory.RestrictedPowerSeries

/-!
# Closed quotients of restricted power series

A homomorphism `φ : B →+* A` exhibits `A` as a topological `B`-algebra quotient of
a finite-variable restricted power series ring when `A` is isomorphic, via a
two-sided continuous ring equivalence commuting with `φ`, to
`RestrictedPowerSeries (Fin n) B ⧸ K` for some closed ideal `K`.
-/

@[expose] public section

universe u

namespace RingHom

variable {B A : Type u} [CommRing B] [TopologicalSpace B] [IsTopologicalRing B]
  [IsLinearTopology B B] [CommRing A] [TopologicalSpace A]

namespace IsClosedQuotientOfRestrictedPowerSeries

end IsClosedQuotientOfRestrictedPowerSeries

end RingHom
