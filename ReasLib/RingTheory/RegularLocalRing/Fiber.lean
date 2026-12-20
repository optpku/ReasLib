/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Tactic.CrossRefAttribute
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import ReasLib.RingTheory.KrullDimension.Fiber
public import ReasLib.RingTheory.RingHom.Fiber.Quotient

@[expose] public section

/-!
# Regularity of closed fibers

@stack 031E

This leaf owns the two standard bridges between a closed fiber, its quotient
presentation, and regularity along a flat local homomorphism.  The statements
are formulated on `Ideal.Fiber`, rather than on a Chapter 10 presentation.
-/

universe u v

open IsLocalRing

namespace Ideal.Fiber

/-- Regularity of the quotient presentation of a closed fiber implies regularity of the canonical
closed fiber. -/
@[stacks 031E]
theorem isRegularLocalRing_of_quotient
    {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]
    [IsLocalRing R]
    [IsRegularLocalRing
      (S ⧸ (maximalIdeal R).map (algebraMap R S))] :
    IsRegularLocalRing ((maximalIdeal R).Fiber S) :=
  IsRegularLocalRing.of_ringEquiv
    (Ideal.Fiber.closedQuotientAlgEquiv (R := R) (S := S)).symm.toRingEquiv

end Ideal.Fiber

namespace IsRegularLocalRing

end IsRegularLocalRing
