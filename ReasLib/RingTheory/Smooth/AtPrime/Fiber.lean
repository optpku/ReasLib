/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.EssentialFiniteness.AtPrime
public import ReasLib.RingTheory.RingHom.Fiber.Local
public import ReasLib.RingTheory.Smooth.AtPrime

@[expose] public section

/-!
# Smoothness at a Prime from the Fiber

The general ring-hom pointwise predicates for finite presentation and
flatness remain in `RingHom.Local.AtPrime`.  This leaf packages their
algebra-side use with the canonical fiber point selected by a target prime.

@stack 00TF
-/

universe u v

namespace Algebra.SmoothAtPrime

variable (R : Type u) (S : Type v) [CommRing R] [CommRing S] [Algebra R S]

/-- The finite-presentation, local-flatness, and canonical-fiber-smoothness
conditions at a target prime. -/
@[stacks 00TF "local smooth-fiber criterion"]
def FiberCriterion (q : PrimeSpectrum S) : Prop :=
  Algebra.FinitePresentationAt R S q ∧
    (algebraMap R S).FlatAt q ∧
      Algebra.SmoothAtPrime (q.asIdeal.under R).ResidueField
        ((q.asIdeal.under R).Fiber S) (fiberPrimeAt R S q)

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]

end Algebra.SmoothAtPrime
