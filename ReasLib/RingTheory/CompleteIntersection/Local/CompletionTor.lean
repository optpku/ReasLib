/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.AdicCompletion.LocalMap
public import ReasLib.RingTheory.CompleteIntersection.Local
public import ReasLib.RingTheory.CompleteIntersection.Local.RingHom
public import ReasLib.RingTheory.LocalRing.ULift
public import ReasLib.RingTheory.RingHom.TorDimension

/-!
# Complete intersections, completion maps, and residue-field Tor

This leaf owns the local criterion comparing complete-intersection local rings
across a local homomorphism.  Its Tor hypothesis is the map-first specialization
of `CategoryTheory.ModuleCat.Tor.EventuallyIsZero`, and its relative condition
uses the canonical map on maximal-ideal completions.
-/

@[expose] public section

open CategoryTheory IsLocalRing

universe u v

namespace RingHom

variable {A : Type u} {B : Type v} [CommRing A] [CommRing B]

namespace HasFiniteTorDimension

end HasFiniteTorDimension

section Local

variable [IsLocalRing A] [IsLocalRing B]
variable [IsNoetherianRing A] [IsNoetherianRing B]
variable {f : A →+* B} [IsLocalHom f]

namespace CompleteIntersection

end CompleteIntersection

end Local

end RingHom
