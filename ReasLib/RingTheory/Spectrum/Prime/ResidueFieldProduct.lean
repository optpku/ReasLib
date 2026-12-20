/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Ring.Pi
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
public import Mathlib.RingTheory.Spectrum.Prime.Defs
public import Mathlib.SetTheory.Cardinal.Basic

/-!
# Product of residue fields over the prime spectrum

For a commutative ring `R`, `PrimeSpectrum.residueFieldPi R` is the product
of the residue fields at all prime ideals of `R`. The factor at a prime
`p` is the residue field of the localization of `R` at `p`.
-/

@[expose] public section

noncomputable section

universe u

open scoped Cardinal

namespace PrimeSpectrum

/-- The product of residue fields of a commutative ring `R`, indexed by `PrimeSpectrum R`. -/
abbrev residueFieldPi (R : Type u) [CommRing R] : Type u :=
  (p : PrimeSpectrum R) → p.asIdeal.ResidueField

end PrimeSpectrum
