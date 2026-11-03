/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.RingHom.PowerImage.Integral
public import ReasLib.RingTheory.RingHom.PowerImage.BaseChange
public import ReasLib.RingTheory.RingHom.Spectrum.BaseChange
public import ReasLib.RingTheory.RingHom.Subintegral
public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Spectral consequences of power-image generation

@stack 0EUH

This leaf owns the residue-field and prime-spectrum consequences of positive
coprime power-image conditions. It deliberately contains no chapter imports;
source entries should only package these owners with their textbook labels.
-/

@[expose] public section

open PrimeSpectrum

universe u v w

namespace RingHom

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S]

namespace PowerImage.Pair

end PowerImage.Pair

namespace PowerImage.SquareCube

namespace BaseChange

end BaseChange

end PowerImage.SquareCube

end RingHom
