/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Tactic.CrossRefAttribute
public import Mathlib.Topology.JacobsonSpace
public import ReasLib.RingTheory.CompleteIntersection.Local
public import ReasLib.RingTheory.CompleteIntersection.Local.RingHom
public import ReasLib.RingTheory.RingHom.TorDimension

/-!
# Local complete intersections and finite Tor dimension

This leaf relates absolute local-complete-intersection conditions across a
finite-type map to the relative local-complete-intersection condition.
-/

@[expose] public section

universe u v

open PrimeSpectrum Set

namespace RingHom

variable {A : Type u} {B : Type v} [CommRing A] [CommRing B]

namespace CompleteIntersection

namespace FiniteTorDimension

end FiniteTorDimension

end CompleteIntersection

end RingHom
