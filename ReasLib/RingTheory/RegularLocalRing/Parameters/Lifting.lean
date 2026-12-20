/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.Tactic.CrossRefAttribute
public import Mathlib.RingTheory.KrullDimension.Regular
public import ReasLib.RingTheory.RegularLocalRing.Parameters
public import ReasLib.RingTheory.Sequence.Annihilator

@[expose] public section

/-!
# Lifting regular parameters from a prime localization

The main theorem combines denominator clearing for a regular system of
parameters with successive annihilator stabilization.  The powered-prefix
condition is exposed through `RingTheory.Sequence.StableAnnihilators`.
-/

universe u

open IsLocalRing

namespace PrimeSpectrum

variable {Λ : Type u} [CommRing Λ]

namespace Parameters

/-- A lift to `Λ` of a regular parameter family at `q`, with prescribed
power containment and stable successive annihilators.  The number of
parameters belongs to the lift rather than to its ambient setup. -/
@[stacks 07FD]
structure Lift (q : PrimeSpectrum Λ) (I : Ideal Λ) (n e : ℕ+) where
  /-- The number of lifted parameters. -/
  length : ℕ
  /-- The lifted parameter family in the original ring. -/
  elements : Fin length → Λ
  /-- Each lifted parameter maps into the maximal ideal at `q`. -/
  memMaximal : ∀ i,
    algebraMap Λ (Localization.AtPrime q.asIdeal) (elements i) ∈
      maximalIdeal (Localization.AtPrime q.asIdeal)
  /-- The localized lifted elements form a regular system of parameters. -/
  regular : IsRegularSystemOfParameters
    (fun i ↦
      (⟨algebraMap Λ (Localization.AtPrime q.asIdeal) (elements i), memMaximal i⟩ :
        maximalIdeal (Localization.AtPrime q.asIdeal)))
  /-- The prescribed positive powers of the lifted parameters lie in `I`. -/
  powMem : ∀ i, elements i ^ (n : ℕ) ∈ I
  /-- Successive annihilators stabilize modulo preceding `e`-th powers. -/
  stable : RingTheory.Sequence.StableAnnihilators elements (e : ℕ)

namespace Lift

/-- Construct a lifted regular parameter family from its defining data. -/
def of {q : PrimeSpectrum Λ} {I : Ideal Λ} {n e : ℕ+} {d : ℕ}
    (elements : Fin d → Λ)
    (memMaximal : ∀ i,
      algebraMap Λ (Localization.AtPrime q.asIdeal) (elements i) ∈
        maximalIdeal (Localization.AtPrime q.asIdeal))
    (regular : IsRegularSystemOfParameters
      (fun i ↦
        (⟨algebraMap Λ (Localization.AtPrime q.asIdeal) (elements i), memMaximal i⟩ :
          maximalIdeal (Localization.AtPrime q.asIdeal))))
    (powMem : ∀ i, elements i ^ (n : ℕ) ∈ I)
    (stable : RingTheory.Sequence.StableAnnihilators elements (e : ℕ)) :
    Lift q I n e where
  length := d
  elements := elements
  memMaximal := memMaximal
  regular := regular
  powMem := powMem
  stable := stable

/-- The localized lift, regarded as a family in the maximal ideal at `q`. -/
def localized {q : PrimeSpectrum Λ} {I : Ideal Λ} {n e : ℕ+}
    (L : Lift q I n e) :
    Fin L.length → maximalIdeal (Localization.AtPrime q.asIdeal) :=
  fun i ↦ ⟨algebraMap Λ (Localization.AtPrime q.asIdeal) (L.elements i), L.memMaximal i⟩

end Lift

end Parameters

end PrimeSpectrum
