/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.FieldTheory.IsSepClosed
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
public import Mathlib.RingTheory.Localization.FractionRing

/-!
# Residue fields, fraction fields, and separable closure

This module re-exports the residue field at a prime ideal, realized as the fraction field of the
quotient by that prime. It also re-exports fraction fields, integral closedness in the fraction
field, and the theory of separably closed fields and separable closures.
-/

@[expose] public section

universe u v

namespace Ideal.ResidueField

end Ideal.ResidueField
