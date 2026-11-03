/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Spectrum.Prime.RingHom
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.Ideal.LocallyNilpotent
public import ReasLib.RingTheory.Invariant.FixedPoints.IdealQuotient
public import ReasLib.RingTheory.RingHom.ShiftPower.Spectrum

@[expose] public section

/-!
# Spectral consequences for quotients of fixed-point subrings

The algebraic quotient map and its polynomial witnesses are owned by
`FixedPoints.Quotient`. This leaf records the kernel, spectrum, and residue-field consequences
without importing any chapter-facing module.

@stack 0H35
-/

open PrimeSpectrum

universe u v

namespace FixedPoints.Quotient

variable {R : Type u} {G : Type v} [CommRing R] [Group G] [MulSemiringAction G R]
variable [Finite G]

-- Proof strategy: use `Ideal.isLocallyNilpotent_iff`.  For `a` in the kernel, apply `kernel_pow J`
-- to the bundled element `⟨a, ha⟩`, evaluate the polynomial identity at `0`, and use
-- `Nat.card_pos` to conclude that `-a`, hence `a`, is nilpotent.

-- Proof strategy: apply `RingHom.ShiftPower.Spectrum.isHomeomorph_comap` to
-- `ker_isLocallyNilpotent J` and `isGenerated J`.

-- Proof strategy: apply
-- `RingHom.ShiftPower.Spectrum.residueField_isPurelyInseparable` to `isGenerated J`.

end FixedPoints.Quotient
