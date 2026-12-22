/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Logic.Function.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.FieldTheory.IsSepClosed
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.FieldTheory.Galois.IsGaloisGroup
public import Mathlib.RingTheory.Invariant.Profinite
public import ReasLib.FieldTheory.Galois.KrullTopology
public import Mathlib.RingTheory.Invariant.Galois
public import ReasLib.Algebra.Group.Action.Stabilizer
public import ReasLib.RingTheory.LocalRing.ResidueField.LiesOver
public import ReasLib.RingTheory.Ideal.Inertia
public import ReasLib.FieldTheory.Galois.IntegralClosure.ProfiniteTame

/-!
# Indices for tame inertia over a separable closure

For a local ring, `integralClosure.SepClosure.primeToIndex` selects the
positive integers coprime to the characteristic of its residue field. In
residue characteristic zero it includes every positive integer. This gives the
prime-to-characteristic indices used in the study of tame inertia.
-/

@[expose] public section

open scoped Pointwise
open Ideal IsLocalRing

universe u v w

namespace integralClosure.SepClosure

variable {A : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
variable (K : Type v) [Field K] [Algebra A K] [IsFractionRing A K]
variable (Ksep : Type w) [Field Ksep] [Algebra A Ksep] [Algebra K Ksep]
  [IsScalarTower A K Ksep] [IsSepClosure K Ksep]

/-- The positive integers prime to the residue characteristic, with all positive integers
included in residue characteristic zero. -/
def primeToIndex (A : Type u) [CommRing A] [IsLocalRing A] : Set ℕ :=
  {order | 0 < order ∧
    (ringChar (maximalIdeal A).ResidueField = 0 ∨
      order.Coprime (ringChar (maximalIdeal A).ResidueField))}

end integralClosure.SepClosure
