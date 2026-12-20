/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.RingTheory.TensorProduct.Maps
public import Mathlib.RingTheory.AdicCompletion.RingHom
public import ReasLib.RingTheory.Topology.Adic.Continuity
public import ReasLib.RingTheory.Completion.LocalRing
public import ReasLib.FieldTheory.GeometricRegularity
public import ReasLib.RingTheory.LocalRing.ResidueField.ClosedFiber
public import ReasLib.RingTheory.RingHom.Fiber.Quotient
public import ReasLib.RingTheory.Smooth.Adic.Basic
import Mathlib.Tactic.CrossRefAttribute

/-!
# Completed Base Change of Complete Local Rings

@stack 07NS
-/

@[expose] public section

noncomputable section

open IsLocalRing
open scoped TensorProduct

universe u v w x

namespace AdicCompletion.BaseChange

/-- The ideal defining completed base change: the image of `maximalIdeal A'` under the right
tensor-factor map `A' → C ⊗[A] A'`. -/
@[stacks 07NS "base-changed completion ideal"]
abbrev ideal (A : Type u) (A' : Type v) [CommRing A] [CommRing A'] [Algebra A A']
    [IsLocalRing A'] (C : Type x) [CommRing C] [Algebra A C] :
    Ideal (C ⊗[A] A') :=
  Ideal.map
    (Algebra.TensorProduct.includeRight (R := A) (A := C) (B := A')).toRingHom
    (maximalIdeal A')

/-- The completion of `C ⊗[A] A'` along the image of `maximalIdeal A'`. -/
@[stacks 07NS "base-changed completion ring"]
abbrev ring (A : Type u) (A' : Type v) [CommRing A] [CommRing A'] [Algebra A A']
    [IsLocalRing A'] (C : Type x) [CommRing C] [Algebra A C] :=
  AdicCompletion (ideal A A' C) (C ⊗[A] A')

/-- The tensor-product map `C ⊗[A] A' → B` induced by compatible maps `C → B` and
`A' → B`. -/
@[stacks 07NS "base-changed tensor-product target map"]
noncomputable def toTarget (A : Type u) (A' : Type v) (B : Type w) (C : Type x)
    [CommRing A] [CommRing A'] [CommRing B] [CommRing C]
    [Algebra A A'] [Algebra A B] [Algebra A C] [Algebra A' B] [Algebra C B]
    [IsScalarTower A A' B] [IsScalarTower A C B] :
    C ⊗[A] A' →+* B :=
  (Algebra.TensorProduct.productMap
    ((Algebra.ofId C B).restrictScalars A)
    ((Algebra.ofId A' B).restrictScalars A)).toRingHom

section Source

variable {A : Type u} {A' : Type v} {B : Type w}
variable [CommRing A] [CommRing A'] [CommRing B]
variable [Algebra A A'] [Algebra A' B] [Algebra A B] [IsScalarTower A A' B]
variable [IsNoetherianRing A] [IsCompleteLocalRing A]
variable [IsNoetherianRing A'] [IsCompleteLocalRing A']
variable [IsNoetherianRing B] [IsCompleteLocalRing B]
variable [IsLocalHom (algebraMap A A')] [IsLocalHom (algebraMap A' B)]

end Source

end AdicCompletion.BaseChange
