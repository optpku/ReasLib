/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.FieldTheory.PrimeField.PowerCriterion
public import ReasLib.RingTheory.RingHom.Spectrum.PowerRange
public import Mathlib.RingTheory.RingHom.PurelyInseparable
public import Mathlib.RingTheory.Spectrum.Prime.RingHom
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Residue fields of positive-power maps

This leaf owns the field-theoretic residue-field alternative for a positive-power-surjective
ring homomorphism.  The ring-theoretic spectrum layer only owns the map predicate and its
purely spectral consequences; the prime-field branch is kept here with the field criterion.

@stack 0BR8
-/

@[expose] public section

universe u v

namespace RingHom

namespace PowerRange

end PowerRange

end RingHom
