/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.Dualizing.Intrinsic
public import ReasLib.AlgebraicGeometry.PuncturedSpectrum
public import ReasLib.AlgebraicGeometry.Scheme.FiniteEtale.Colimits
public import ReasLib.AlgebraicGeometry.Scheme.Spec.IdealSubobject
public import ReasLib.RingTheory.Ideal.Principal
public import ReasLib.RingTheory.LocalRing.Quotient
public import ReasLib.AlgebraicGeometry.PuncturedSpectrum.Purity
public import ReasLib.RingTheory.CohenMacaulay.SerreCondition
public import ReasLib.RingTheory.Depth
public import Mathlib.Algebra.Homology.LocalCohomology
public import Mathlib.Algebra.Regular.Defs
public import Mathlib.Order.WithBotTop
public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.Spectrum.Prime.Noetherian

/-!
# Depth and dimension conditions for finite étale purity

For a Noetherian local ring `A` and an element `f` of its maximal ideal,
`dualizingCompleteNeighborhoodAlternative` packages two conditions. The first
requires Serre's condition `(S₂)` on `A[1/f]` and dimension at least four for
each minimal component meeting `D(f)`. The second requires the sum of the local
depth and the dimension of the prime quotient to exceed three at every prime in
`D(f)` whose closure meets `V(f)` away from the closed point.

`hasPurityAtMaximalsAway` requires finite étale covers of the punctured
spectrum to extend over the spectrum at each maximal localization of `A[1/f]`.
-/

@[expose] public section

open CategoryTheory
open AlgebraicGeometry
open AlgebraicGeometry.Scheme
open AlgebraicGeometry.PuncturedSpectrum
open IsLocalRing

noncomputable section

universe u

namespace AlgebraicGeometry.PuncturedSpectrum

variable {A : Type u} [CommRing A] [IsNoetherianRing A] [IsLocalRing A]
variable (f : maximalIdeal A)

/-- Either localization away from an element satisfies `(S₂)` and every minimal
component not containing it has dimension at least four, or every prime outside
its zero locus whose closure meets that locus beyond the closed point has depth
plus quotient dimension greater than three. -/
def dualizingCompleteNeighborhoodAlternative : Prop :=
  (SerreConditionS (Localization.Away (f : A)) 2 ∧
    ∀ p : PrimeSpectrum A,
      p.asIdeal ∈ minimalPrimes A →
        (f : A) ∉ p.asIdeal →
          (4 : WithBot ℕ∞) ≤ ringKrullDim (A ⧸ p.asIdeal)) ∨
  (∀ p : PrimeSpectrum A,
    p ∉ PrimeSpectrum.zeroLocus ({(f : A)} : Set A) →
      PrimeSpectrum.zeroLocus (p.asIdeal : Set A) ∩
          PrimeSpectrum.zeroLocus ({(f : A)} : Set A) ≠
        {closedPoint A} →
        (3 : EInt) <
          ((WithTop.map Int.ofNat
            (moduleDepth (Localization.AtPrime p.asIdeal)
              (LocalizedModule.AtPrime p.asIdeal A)) : WithTop ℤ) : EInt) +
            WithBot.map (WithTop.map Int.ofNat)
              (ringKrullDim (A ⧸ p.asIdeal)))

/-- The neighborhood alternative is equivalent to the explicit disjunction of
the Serre and component-dimension conditions with the restricted primewise
depth-dimension inequality. -/
theorem dualizingCompleteNeighborhoodAlternative_iff :
    dualizingCompleteNeighborhoodAlternative f ↔
      (SerreConditionS (Localization.Away (f : A)) 2 ∧
        ∀ p : PrimeSpectrum A,
          p.asIdeal ∈ minimalPrimes A →
            (f : A) ∉ p.asIdeal →
              (4 : WithBot ℕ∞) ≤ ringKrullDim (A ⧸ p.asIdeal)) ∨
      (∀ p : PrimeSpectrum A,
        p ∉ PrimeSpectrum.zeroLocus ({(f : A)} : Set A) →
          PrimeSpectrum.zeroLocus (p.asIdeal : Set A) ∩
              PrimeSpectrum.zeroLocus ({(f : A)} : Set A) ≠
            {closedPoint A} →
            (3 : EInt) <
              ((WithTop.map Int.ofNat
                (moduleDepth (Localization.AtPrime p.asIdeal)
                  (LocalizedModule.AtPrime p.asIdeal A)) : WithTop ℤ) : EInt) +
                WithBot.map (WithTop.map Int.ofNat)
                  (ringKrullDim (A ⧸ p.asIdeal))) := Iff.rfl

/-- Purity of `(A_f)_p` at every maximal ideal `p` of `A_f`. -/
def hasPurityAtMaximalsAway : Prop :=
  ∀ (p : Ideal (Localization.Away (f : A))) [p.IsPrime],
    p.IsMaximal → HasPurity (Localization.AtPrime p)

/-- Purity at maximal localizations away from an element is equivalent to purity
at the localization of each maximal ideal of that localization. -/
theorem hasPurityAtMaximalsAway_iff :
    hasPurityAtMaximalsAway f ↔
      ∀ (p : Ideal (Localization.Away (f : A))) [p.IsPrime],
        p.IsMaximal → HasPurity (Localization.AtPrime p) := Iff.rfl

end AlgebraicGeometry.PuncturedSpectrum
