/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.RingTheory.Localization.FractionRing
public import ReasLib.RingTheory.Etale.Weakly
import Mathlib.Tactic.CrossRefAttribute

/-!
# Integral closure after weakly etale base change

A weakly etale algebra over a normal domain remains integrally closed inside the tensor product
with a fraction field of the base.

@stack 092W
-/

@[expose] public section

open scoped TensorProduct

universe u

namespace Algebra.WeaklyEtale

variable {A B K : Type u} [CommRing A] [CommRing B] [Field K]
variable [Algebra A B] [Algebra A K] [IsFractionRing A K] [IsIntegrallyClosed A]

end Algebra.WeaklyEtale
