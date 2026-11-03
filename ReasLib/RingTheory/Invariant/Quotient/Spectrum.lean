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
public import ReasLib.RingTheory.Invariant.Quotient
public import ReasLib.RingTheory.RingHom.ShiftPower.Spectrum

@[expose] public section

/-!
# Spectral consequences for fixed points of quotients

The quotient construction lives in `Invariant.Quotient`; this leaf contains only the finite-group
consequences.  Splitting the layers keeps the algebraic construction usable without importing
prime-spectrum or residue-field infrastructure.
@stack 09EG
-/

open PrimeSpectrum

universe u v

namespace Ideal.Quotient.FixedPoints

variable {R : Type u} {G : Type v} [CommRing R] [Group G] [MulSemiringAction G R]
variable [Finite G]
variable (I : Ideal R) (hI : I.IsStable G)

-- Proof strategy: give `fixedPointsMap I hI` its canonical algebra structure and prove top
-- generation elementwise.  For a fixed quotient class `b`, apply
-- `MulSemiringActionHom.exists_monic_map_eq_orbit` to the surjective equivariant map
-- `Ideal.Quotient.mkHom I hI`; map the resulting polynomial through the source quotient and use
-- `Ideal.Quotient.fixedPointsMap_comp_mk` plus `Polynomial.map_map` to obtain the required
-- shift-power witness.  Finish with `Algebra.subset_adjoin` and `Nat.card_pos`.

-- Proof strategy: apply `RingHom.ShiftPower.isIntegral` to `map_isGenerated I hI`.

-- Proof strategy: apply `RingHom.ShiftPower.Spectrum.isHomeomorph_comap` with
-- `map_isGenerated I hI`; rewrite the kernel using `Ideal.Quotient.FixedPoints.map_ker`, after
-- which local nilpotence is the order-theoretic fact `⊥ ≤ Ideal.nilradical _`.

-- Proof strategy: apply
-- `RingHom.ShiftPower.Spectrum.residueField_isPurelyInseparable` to `map_isGenerated I hI`.

-- Proof strategy: assemble `map_isIntegral I hI`, `map_isHomeomorph I hI`, and
-- `map_residueField I hI` into the stated nested conjunction.

end Ideal.Quotient.FixedPoints
