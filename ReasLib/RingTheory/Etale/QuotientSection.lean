/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Algebra.Prod
public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.RingTheory.Idempotents
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
public import ReasLib.RingTheory.Ideal.IdempotentLifting
import Mathlib.Tactic.CrossRefAttribute

/-!
# Product decompositions from etale quotient sections

An etale algebra map to `A / I` splits the reduction of the etale algebra. Passing to the
integral closure gives a corresponding quotient factor, and integral-algebra idempotent lifting
promotes that factor to a product decomposition before reduction.

@stack 0EM1
@stack 0EM3
@stack 0EM4
-/

@[expose] public section

universe u v

namespace Algebra.Etale

section QuotientSection

variable {A : Type u} {A' : Type v} [CommRing A] [CommRing A'] [Algebra A A']
variable (I : Ideal A)

local notation "Abar" => A ⧸ I
local notation "Q" => A' ⧸ Ideal.map (algebraMap A A') I
local notation "B'" => integralClosure A A'
local notation "IB'" => Ideal.map (algebraMap A B') I

end QuotientSection

end Algebra.Etale

namespace Ideal.HasIntegralAlgebraIdempotentLifting

section IntegralClosure

variable {A : Type u} {A' : Type (max u v)} [CommRing A] [CommRing A'] [Algebra A A']
variable (I : Ideal A)

local notation "B'" => integralClosure A A'

end IntegralClosure

end Ideal.HasIntegralAlgebraIdempotentLifting
