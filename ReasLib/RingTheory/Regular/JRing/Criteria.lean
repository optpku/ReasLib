/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Data.List.TFAE
public import Mathlib.FieldTheory.PurelyInseparable.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
public import ReasLib.RingTheory.Regular.JRing.FiniteFractionModel
public import ReasLib.RingTheory.Localization.FractionRing.Separable
public import ReasLib.RingTheory.Ideal.Quotient.PrimeSpectrum
public import ReasLib.Topology.LocallyClosed.FiniteUnion
public import Mathlib.RingTheory.Spectrum.Prime.Noetherian
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Equivalent criteria for J-2 rings

@stack 07PC

The three useful equivalences are exposed separately.  The four-way `TFAE`
is retained as a compact source-facing summary.
-/

universe u v

namespace IsJ2Ring

/-- A ring has residue models when every finite purely inseparable extension of a prime residue
field has a compatible finite `J-0` domain model with that fraction field. -/
@[stacks 07PC "finite J-0 models of purely inseparable residue extensions"]
def HasResidueModels (R : Type u) [CommRing R] : Prop :=
  ∀ (p : Ideal R) [p.IsPrime] (L : Type v) [Field L] [Algebra p.ResidueField L]
    [FiniteDimensional p.ResidueField L] [IsPurelyInseparable p.ResidueField L],
    Nonempty
      (IsJ0Ring.FiniteFractionModel
        ((algebraMap p.ResidueField L).comp (algebraMap R p.ResidueField)))

end IsJ2Ring
