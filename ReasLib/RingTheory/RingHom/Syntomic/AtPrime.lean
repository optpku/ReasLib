/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Data.List.TFAE
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.CompleteIntersection.RelativeGlobal.RingHom
public import ReasLib.RingTheory.RingHom.Fiber.Local.CompleteIntersection
public import ReasLib.RingTheory.RingHom.Local.AtPrime
public import ReasLib.RingTheory.RingHom.Syntomic.Basic

@[expose] public section

/-!
# Syntomic Ring Homomorphisms at a Prime

The elementary pointwise predicates in this leaf are phrased for an arbitrary
ring homomorphism, so users do not need to install an ambient `Algebra`
instance merely to formulate a local criterion.

@stack 00SY
-/

universe u v

namespace RingHom

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S]

/-- A ring homomorphism is syntomic at `q` when it is syntomic on a
principal-open neighbourhood of `q`. -/
@[stacks 00SY "syntomic at a prime"]
def SyntomicAtPrime (f : R →+* S) (q : PrimeSpectrum S) : Prop :=
  AtPrime (fun g ↦ g.Syntomic) f q

namespace SyntomicAtPrime

/-- The local finite-presentation, flatness, and complete-intersection-fiber
criterion for syntomicity at a target prime. -/
@[stacks 00SY "local criterion for syntomicity at a prime"]
def LocalCriterion (f : R →+* S) (q : PrimeSpectrum S) : Prop :=
  f.FinitePresentationAt q ∧ f.FlatAt q ∧
    RingHom.Fiber.IsCompleteIntersectionAt f q

end SyntomicAtPrime

namespace Syntomic

end Syntomic

namespace HasLocalCompleteIntersectionFibers

end HasLocalCompleteIntersectionFibers

namespace SyntomicAtPrime

end SyntomicAtPrime

namespace IsRelativeGlobalCompleteIntersection.AtPrime

end IsRelativeGlobalCompleteIntersection.AtPrime

namespace SyntomicAtPrime.LocalCriterion

end SyntomicAtPrime.LocalCriterion

end RingHom
