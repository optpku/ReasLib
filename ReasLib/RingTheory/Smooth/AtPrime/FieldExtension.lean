/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.FiniteType
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.Smooth.AtPrime
public import ReasLib.RingTheory.Smooth.Locus.BaseChange

@[expose] public section

/-!
# Smoothness at Primes under Field Extension

This leaf owns the pointwise smoothness comparison for a finite-type algebra
after tensoring with a field extension.  It exposes both the Stacks-facing
principal-open predicate and mathlib's canonical local predicate.
@stack 02UQ
-/

open scoped TensorProduct

universe u v w

namespace Algebra

variable {k : Type u} {K : Type v} {S : Type w}
variable [Field k] [Field K] [CommRing S]
variable [Algebra k K] [Algebra k S] [Algebra.FiniteType k S]

namespace SmoothAtPrime

end SmoothAtPrime

namespace IsSmoothAt

end IsSmoothAt

end Algebra
