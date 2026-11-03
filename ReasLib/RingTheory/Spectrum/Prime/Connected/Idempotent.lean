/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Data.List.TFAE
public import Mathlib.RingTheory.Localization.Away.Lemmas
public import ReasLib.RingTheory.Ideal.Idempotent
public import ReasLib.RingTheory.Ideal.Quotient.PrimeSpectrum
public import ReasLib.RingTheory.Spectrum.Prime.Connected
public import ReasLib.Topology.ConnectedComponents.Clopen
import Mathlib.Tactic.CrossRefAttribute

/-!
# Connected pieces of prime spectra and idempotents

@stack 04PP
@stack 00EG
@stack 00EM

This leaf connects the intrinsic idempotent APIs for rings and ideals with connected components
and complementary open decompositions of affine prime spectra.
-/

@[expose] public section

open Set Topology

universe u

namespace PrimeSpectrum

variable {R : Type u} [CommRing R]

namespace IdempotentIdeal

end IdempotentIdeal

end PrimeSpectrum
