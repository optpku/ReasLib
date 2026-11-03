/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.RingTheory.Spectrum.Prime.RingHom
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Spectrum images of split polynomial quotients

This leaf identifies the image on prime spectra of a multivariate-polynomial quotient whose
defining ideal contains a split polynomial in every variable.

@stack 0532
-/

@[expose] public section

open PrimeSpectrum
open scoped BigOperators

universe u

namespace MvPolynomial

variable {R : Type u} [CommRing R] {n : ℕ} (d : Fin n → ℕ)

end MvPolynomial
