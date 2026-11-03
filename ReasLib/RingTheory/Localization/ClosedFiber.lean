/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.LinearAlgebra.QuotientByIdeal.Mapped
public import ReasLib.RingTheory.Ideal.AssociatedPrime.Finiteness
public import ReasLib.RingTheory.Ideal.AssociatedPrime.Quotient
public import ReasLib.RingTheory.Ideal.AssociatedPrime.ZeroDivisor
public import ReasLib.RingTheory.Localization.PrimeAvoidance
import Mathlib.Tactic.CrossRefAttribute

/-!
# Localization at regular elements of a closed-fiber module

This file describes the prime and maximal spectra obtained by localizing a ring at the
elements acting regularly on a finite module over its Noetherian closed fiber.
-/

@[expose] public section

universe u v w

namespace Module.ClosedFiberLocalization

variable {R : Type u} {S : Type v} {N : Type w}
variable [CommRing R] [CommRing S] [Algebra R S] [IsLocalRing R]
variable [AddCommGroup N] [Module S N]
variable [IsNoetherianRing
  (S ⧸ Ideal.map (algebraMap R S) (IsLocalRing.maximalIdeal R))]
variable [Module.Finite
  (S ⧸ Ideal.map (algebraMap R S) (IsLocalRing.maximalIdeal R))
  (N ⧸ (Ideal.map (algebraMap R S) (IsLocalRing.maximalIdeal R) •
    (⊤ : Submodule S N)))]

end Module.ClosedFiberLocalization
