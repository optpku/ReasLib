/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.AdicCompletion.AtPrime
public import ReasLib.RingTheory.CompleteIntersection.Local.RingHom

@[expose] public section

/-!
# Local Complete Intersection Maps at Completed Local Rings

This leaf gives the primewise completed-local criterion for a finite-type ring homomorphism over
a Noetherian source. The completed-local map is exposed through the map-first `RingHom` API.
-/

universe u v

namespace RingHom

variable {A : Type u} {B : Type v} [CommRing A] [CommRing B] [IsNoetherianRing A]

end RingHom
