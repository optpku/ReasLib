/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Tactic.CrossRefAttribute
public import Mathlib.RingTheory.RingHom.Flat
public import ReasLib.RingTheory.CompleteIntersection.Local
public import ReasLib.RingTheory.RegularLocalRing.Fiber
public import ReasLib.RingTheory.RingHom.Fiber.Map

/-!
# Complete intersections under flat local maps

This leaf owns the source-and-closed-fiber criterion for a flat local map of
Noetherian local rings.
-/

@[expose] public section

open IsLocalRing

universe u v

namespace RingHom.CompleteIntersection

variable {A : Type u} {B : Type v} [CommRing A] [CommRing B]
variable [IsLocalRing A] [IsLocalRing B]
variable [IsNoetherianRing A] [IsNoetherianRing B]

namespace Completion

end Completion

namespace FlatLocal

end FlatLocal

end RingHom.CompleteIntersection

namespace IsCompleteIntersectionLocalRing

variable {A : Type u} {B : Type v} [CommRing A] [CommRing B]
variable [IsLocalRing A] [IsLocalRing B]
variable [IsNoetherianRing A] [IsNoetherianRing B]
variable [Algebra A B] [IsLocalHom (algebraMap A B)] [Module.Flat A B]

end IsCompleteIntersectionLocalRing
