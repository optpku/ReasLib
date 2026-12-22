/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.AdicCompletion.Algebra
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Mathlib.Order.WithBotTop
public import Mathlib.Algebra.Module.LocalizedModule.AtPrime
public import Mathlib.RingTheory.KrullDimension.Module
public import ReasLib.RingTheory.Depth
public import ReasLib.RingTheory.Ideal.Localization
public import ReasLib.Algebra.Homology.DerivedCategory.Dualizing
public import ReasLib.Algebra.Homology.DerivedCategory.LocalCohomology.CohomologicalDimension

/-!
# Depth conditions for algebraization

For a finite module over a Noetherian ring, `PrimeChainDepthCondition` imposes a depth
alternative on chains `p ≤ r ≤ q` with `p` outside `V(I)`, `r` in `V(I)` outside
`T`, and `q` in `T`. It asks for a lower bound on the depth at `p` or a
strict lower bound on that depth plus the Krull dimension of the localization at
`q` of the quotient by `p`.

`CompletedPuncturedDepthCondition` localizes at each prime in `T` and completes
the ring and module along the localized ideal. It requires a strict lower bound
on depth at primes outside the completed vanishing locus whose closures meet that
locus exactly at the prime given by the extended maximal ideal.
-/

@[expose] public section

open CategoryTheory

universe u v

namespace Ideal.LocalCohomology

variable {A : Type u} [CommRing A] [IsNoetherianRing A]
variable {M : Type v} [AddCommGroup M] [Module A M] [Module.Finite A M]

/-- The depth alternative along prime chains outside, on, and inside a chosen locus. -/
def PrimeChainDepthCondition (I : Ideal A) (T : Set (PrimeSpectrum A))
    (M : Type v) [AddCommGroup M] [Module A M] (s d : ℤ) : Prop :=
  ∀ p r q : PrimeSpectrum A,
    p.asIdeal ≤ r.asIdeal → r.asIdeal ≤ q.asIdeal →
      p ∉ PrimeSpectrum.zeroLocus (I : Set A) →
        r ∈ PrimeSpectrum.zeroLocus (I : Set A) → r ∉ T → q ∈ T →
          (s : EInt) ≤
              ((WithTop.map Int.ofNat
                (moduleDepth (Localization.AtPrime p.asIdeal)
                  (LocalizedModule.AtPrime p.asIdeal M)) : WithTop ℤ) : EInt) ∨
            ((d + s : ℤ) : EInt) <
              ((WithTop.map Int.ofNat
                (moduleDepth (Localization.AtPrime p.asIdeal)
                  (LocalizedModule.AtPrime p.asIdeal M)) : WithTop ℤ) : EInt) +
                WithBot.map (WithTop.map Int.ofNat)
                  (ringKrullDim (p.asIdeal.quotientAtPrime q))

/-- The depth bound on the punctured `I`-adic completion at every prime in `T`. -/
def CompletedPuncturedDepthCondition (I : Ideal A) (T : Set (PrimeSpectrum A))
    (M : Type v) [AddCommGroup M] [Module A M] (s : ℤ) : Prop :=
  ∀ q : PrimeSpectrum A, q ∈ T →
    let A_q := Localization.AtPrime q.asIdeal
    let I_q := I.localizationAtPrime q
    let A' := AdicCompletion I_q A_q
    let M' := AdicCompletion I_q (LocalizedModule.AtPrime q.asIdeal M)
    let I' : Ideal A' := I_q.map (algebraMap A_q A')
    let m' : Ideal A' :=
      (IsLocalRing.maximalIdeal A_q).map (algebraMap A_q A')
    ∀ p' : PrimeSpectrum A',
      p' ∉ PrimeSpectrum.zeroLocus (I' : Set A') →
        PrimeSpectrum.zeroLocus p'.asIdeal ∩
            PrimeSpectrum.zeroLocus (I' : Set A') =
          {r | r.asIdeal = m'} →
          (s : EInt) <
            ((WithTop.map Int.ofNat
              (moduleDepth (Localization.AtPrime p'.asIdeal)
                (LocalizedModule.AtPrime p'.asIdeal M')) : WithTop ℤ) : EInt)

namespace AlgebraizationSituation

end AlgebraizationSituation

end Ideal.LocalCohomology
