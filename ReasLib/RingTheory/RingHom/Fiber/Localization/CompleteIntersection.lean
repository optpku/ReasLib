/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.CompleteIntersection.OverField.Locality
public import ReasLib.RingTheory.RingHom.Fiber.Localization

@[expose] public section

/-!
# Complete-Intersection Fibers and Principal Localization

This leaf transports the local complete-intersection condition across the
canonical residue-field-fiber/principal-localization equivalence.
-/

universe u v

namespace Ideal.Fiber

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]

end Ideal.Fiber
