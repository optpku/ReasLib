/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.RingTheory.AdicCompletion.Algebra
public import Mathlib.RingTheory.AdicCompletion.Functoriality
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Quotients of adic completions

This file owns the canonical map from a `J`-adic completion to a quotient
`R ⧸ I` whenever a power of `J` is contained in `I`.  The construction is
independent of divided powers and of any primality hypothesis.
-/

noncomputable section

universe u

namespace AdicCompletion

variable {R : Type u} [CommRing R]

/-- The canonical map from the `J`-adic completion of `R` to `R ⧸ I`, evaluated at any
stage `n` for which `J ^ n ≤ I`. -/
@[stacks 07KD "completion-to-quotient map"]
noncomputable def toQuotient (J I : Ideal R) (n : ℕ) (h : J ^ n ≤ I) :
    AdicCompletion J R →+* R ⧸ I :=
  (Ideal.Quotient.factor h).comp (AdicCompletion.evalₐ J n).toRingHom

namespace Principal

end Principal

end AdicCompletion
