/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Henselian.ZeroLocus
public import ReasLib.RingTheory.Spectrum.Prime.Connected
import Mathlib.Tactic.CrossRefAttribute

/-!
# Connected zero loci of henselian pairs

@stack 09Y6

For a henselian pair `(A, I)`, adding `I` to a prime ideal cuts out a connected closed subset of
`PrimeSpectrum A`.
-/

@[expose] public section

universe u

namespace PrimeSpectrum

variable {A : Type u} [CommRing A]

end PrimeSpectrum
