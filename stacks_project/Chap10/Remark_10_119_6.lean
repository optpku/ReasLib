/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.AdicCompletion.AnalyticallyUnramified
public import ReasLib.RingTheory.AdicCompletion.AnalyticallyUnramified.Counterexample
public import ReasLib.RingTheory.LocalRing.Kollar.Determinantal
public import ReasLib.RingTheory.Spectrum.Maximal.Finite
public import stacks_project.Chap10.Example_10_119_5

/-!
# Iterated Finite Overrings of One-Dimensional Semilocal Domains

Starting from a nonregular maximal localization of a one-dimensional semilocal Noetherian domain,
one may repeatedly pass to a strict finite overring in the same fraction field. Nonreduced
completions yield sequences which never stabilize, while reduced maximal-local completions force
the procedure to stop.

@stack 00PC
-/

@[expose] public section

noncomputable section

universe u

open IsLocalRing

/-- A sequence of finite one-dimensional semilocal Noetherian overrings inside the fixed fraction
field. At each stage the construction stops at a regular ring and otherwise enlarges strictly. -/
def IsFiniteSemilocalDomainOverringSequence
    {R : Type u} [CommRing R] [IsDomain R]
    (S : ℕ → Subalgebra R (FractionRing R)) : Prop :=
  S 0 = ⊥ ∧
    ∀ n,
      IsNoetherianRing (S n) ∧
        IsDomain (S n) ∧
          Finite (MaximalSpectrum (S n)) ∧
            ringKrullDim (S n) = 1 ∧
              IsFractionRing (S n) (FractionRing R) ∧
                ∃ hle : S n ≤ S (n + 1),
                  (Subalgebra.inclusion hle).toRingHom.Finite ∧
                    ((IsRegularRing (S n) ∧ S (n + 1) = S n) ∨
                      (¬ IsRegularRing (S n) ∧ S n < S (n + 1)))

section General

variable {R : Type u} [CommRing R] [IsDomain R] [IsNoetherianRing R]
  [Finite (MaximalSpectrum R)]

end General

section PositiveCharacteristic

open scoped PthPowerSubfield

variable (k : Type u) [Field k] (p : ℕ) [Fact p.Prime] [ExpChar k p]
  (f : PowerSeries k)

local notation "A" => finitePthPowerCoefficientSubring k p
local notation "R" => finitePthPowerCoefficientAdjoinSubring k p f

end PositiveCharacteristic

section Stopping

variable {R : Type u} [CommRing R] [IsDomain R] [IsNoetherianRing R]
  [Finite (MaximalSpectrum R)]

end Stopping

#check @IsFiniteSemilocalDomainOverringSequence

#print axioms IsFiniteSemilocalDomainOverringSequence
