/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Generic residue fields in finite fraction-field extensions

For a compatible extension of domains with a finite-dimensional extension of
fraction fields, the residue-field extension at the generic points is finite.
-/

@[expose] public section

universe u v w

namespace Ideal.ResidueField

variable {A : Type u} {B : Type v} {L : Type w}
variable [CommRing A] [IsDomain A] [CommRing B] [IsDomain B]
variable [Field L] [Algebra A B] [Algebra A L] [Algebra B L]
variable [Algebra (FractionRing A) L]
variable [IsScalarTower A B L] [IsScalarTower A (FractionRing A) L]
variable [IsFractionRing B L] [FiniteDimensional (FractionRing A) L]

end Ideal.ResidueField
