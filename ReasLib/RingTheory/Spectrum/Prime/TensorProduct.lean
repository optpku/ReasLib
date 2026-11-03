/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Spectrum.Prime.Irreducible
public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.FieldTheory.IsSepClosed
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Irreducibility of Tensor-Product Spectra

This leaf owns the separably-closed tensor-product criterion in ring language.
The geometric proof may use the affine scheme API, but the reusable interface
only exposes prime spectra and minimal primes.

@stack 00I7
-/

@[expose] public section

open scoped TensorProduct

universe u

namespace PrimeSpectrum

variable {k R S : Type u}
variable [Field k] [IsSepClosed k]
variable [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]

end PrimeSpectrum
