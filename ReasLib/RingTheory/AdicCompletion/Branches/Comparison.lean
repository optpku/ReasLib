/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.AdicCompletion.Branches
public import ReasLib.RingTheory.Henselian.Henselization.Completion
public import ReasLib.RingTheory.Ideal.MinimalPrime.Flat
import Mathlib.Tactic.CrossRefAttribute

/-!
# Branch numbers and henselization-completion comparison

The canonical comparison from a henselization to the maximal-ideal completion contracts minimal
primes surjectively. Consequently, ordinary and geometric branch numbers cannot decrease after
completion.

@stack 0C28
-/

@[expose] public section

noncomputable section

open IsLocalRing

universe u v w

namespace IsHenselizationOf.Completion.Comparison

variable {A : Type u} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
variable {Ah : Type v} [CommRing Ah] [Algebra A Ah] [IsHenselizationOf A Ah]

local notation "ACompletion" => AdicCompletion (maximalIdeal A) A

-- Proof strategy: identify `iota` with the canonical map from the henselization to the
-- maximal-ideal completion, then combine flatness of completion with surjectivity on spectra.

-- Proof strategy: apply contraction of minimal primes along the faithfully flat comparison
-- `faithfullyFlat iota`, using the canonical prime structure carried by `Q`.

-- Proof strategy: unfold `minimalPrimeMap`; the underlying ideal of the resulting subtype is
-- definitionally the contraction of `Q`.

-- Proof strategy: use lying over for the faithfully flat comparison to lift a minimal prime of
-- `Ah`, then choose a minimal prime below the lift and contract it using minimality.

end IsHenselizationOf.Completion.Comparison

namespace BranchNumber

-- Proof strategy: instantiate the canonical henselization-to-completion comparison, apply
-- `minimalPrimeMap_surjective`, and turn its surjectivity into the corresponding `encard` bound.

end BranchNumber

namespace GeometricBranchNumber

-- Proof strategy: apply `BranchNumber.le_completion` to the chosen strict henselization and
-- rewrite the two branch-number carriers by the strict-henselization definitions.

end GeometricBranchNumber
