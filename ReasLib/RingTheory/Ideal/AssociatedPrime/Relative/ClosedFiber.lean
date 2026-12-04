/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Ideal.AssociatedPrime.Relative
public import ReasLib.RingTheory.Localization.ClosedFiber.UniversallyInjective

/-!
# Relative associated primes and the closed fiber

This module brings together the theory of relative associated primes and the
closed-fiber localization framework for universal injectivity. The closed fiber
over a local base is formed by reducing the algebra and its module modulo the
maximal ideal of the base.
-/

@[expose] public section

universe u v w

namespace relativeAssassin

variable {R : Type u} {S : Type v} {N : Type w}
variable [CommRing R] [IsLocalRing R] [CommRing S] [Algebra R S]
variable [AddCommGroup N] [Module S N] [Module R N] [IsScalarTower R S N]
variable [Module.Projective R N]
variable [IsNoetherianRing
  (S ⧸ Ideal.map (algebraMap R S) (IsLocalRing.maximalIdeal R))]
variable [Module.Finite
  (S ⧸ Ideal.map (algebraMap R S) (IsLocalRing.maximalIdeal R))
  (N ⧸ (Ideal.map (algebraMap R S) (IsLocalRing.maximalIdeal R) •
    (⊤ : Submodule S N)))]

end relativeAssassin
