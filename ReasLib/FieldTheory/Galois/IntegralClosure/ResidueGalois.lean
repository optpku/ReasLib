/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.FieldTheory.IsSepClosed
public import Mathlib.FieldTheory.SeparableClosure
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import ReasLib.FieldTheory.Galois.IntegralClosure.ResidueField
public import ReasLib.RingTheory.Ideal.Inertia

/-!
# Residue fields and inertia in Galois extensions

This module brings together Mathlib's closure theory and discrete valuation rings
with ReasLib's residue-field theory for Galois integral closures. It also re-exports
the theory of decomposition groups and wild and tame inertia for ideals.
-/

@[expose] public section

open scoped Pointwise
open Ideal IsLocalRing Ideal.ResidueField.Invariant

universe u v w

namespace integralClosure.SepClosure

variable {A : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
variable (K : Type v) [Field K] [Algebra A K] [IsFractionRing A K]
variable (Ksep : Type w) [Field Ksep] [Algebra A Ksep] [Algebra K Ksep]
  [IsScalarTower A K Ksep] [IsSepClosure K Ksep]

include K

end integralClosure.SepClosure
