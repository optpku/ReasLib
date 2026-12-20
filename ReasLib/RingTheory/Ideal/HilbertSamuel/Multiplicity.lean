/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.RingTheory.Ideal.HilbertSamuel.Dimension
public import ReasLib.RingTheory.RegularLocalRing.Parameters
import Mathlib.Tactic.CrossRefAttribute

/-!
# Hilbert--Samuel Multiplicity

This file defines Hilbert--Samuel multiplicity from the canonical
Hilbert--Samuel `χ`-polynomial and records its characterization in the support
dimension, together with the multiplicity-versus-colength bound for parameter
ideals.
-/

@[expose] public section

universe u v

namespace Ideal.HilbertSamuel

/-- The degree-`d` algebraic multiplicity is `d!` times the degree-`d` coefficient of the
canonical Hilbert--Samuel `χ`-polynomial. -/
noncomputable def multiplicityInDegree {R : Type u} [CommRing R]
    (I : Ideal R) (M : Type v) [AddCommGroup M] [Module R M] (d : ℕ) : ℚ :=
  (d.factorial : ℚ) * (chiPolynomial I M).coeff d

/-- The algebraic multiplicity is the normalized leading coefficient of the canonical
Hilbert--Samuel `χ`-polynomial. -/
noncomputable def multiplicity {R : Type u} [CommRing R]
    (I : Ideal R) (M : Type v) [AddCommGroup M] [Module R M] : ℚ :=
  ((chiPolynomial I M).natDegree.factorial : ℚ) * (chiPolynomial I M).leadingCoeff

section Local

variable {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
variable {M : Type v} [AddCommGroup M] [Module R M] [Module.Finite R M]

end Local

open IsLocalRing

variable {R : Type u} [CommRing R] [IsLocalRing R]
variable [hNoetherian : IsNoetherianRing R]
include hNoetherian

-- Proof strategy: compare the Hilbert--Samuel `χ`-function of the parameter
-- ideal with the standard degree-`d` binomial growth bounded by
-- `Module.length R (R ⧸ parameterIdeal x)`.  Transfer the eventual inequality
-- to the representing polynomial and compare leading coefficients; multiply
-- by `d.factorial` and transport the resulting natural-number inequality to
-- `ℕ∞`.

end Ideal.HilbertSamuel
