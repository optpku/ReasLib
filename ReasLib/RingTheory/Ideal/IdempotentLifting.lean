/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.RingTheory.Finiteness.Basic
public import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
public import ReasLib.Algebra.Group.Idempotent.Map
public import Mathlib.RingTheory.Idempotents
public import ReasLib.RingTheory.Ideal.LocallyNilpotent
import Mathlib.Tactic.CrossRefAttribute

/-!
# Idempotent lifting along ideals

This module aggregates reusable idempotent-lifting APIs.  Its commutative-algebra
predicates say that reduction modulo an ideal lifts idempotents after finite or
integral algebra extensions; the child leaves separately own nilpotent-element
correction and locally nilpotent quotient lifting.  These are properties of the
mathematics, rather than of a particular Chapter 15 presentation of henselian pairs.

@stack 09XI
-/

@[expose] public section

universe u v

section

variable {A : Type u} [CommRing A]

namespace Ideal

/-- Reduction modulo the extension of `I` lifts idempotents for every finite `A`-algebra. -/
@[stacks 09XI "finite-algebra idempotent lifting criterion"]
def HasFiniteAlgebraIdempotentLifting (I : Ideal A) : Prop :=
  ∀ ⦃B : Type (max u v)⦄ [CommRing B] [Algebra A B] [Module.Finite A B],
    Function.Bijective (Ideal.Quotient.mk (Ideal.map (algebraMap A B) I)).idempotentMap

/-- Reduction modulo the extension of `I` lifts idempotents for every integral `A`-algebra. -/
@[stacks 09XI "integral-algebra idempotent lifting criterion"]
def HasIntegralAlgebraIdempotentLifting (I : Ideal A) : Prop :=
  ∀ ⦃B : Type (max u v)⦄ [CommRing B] [Algebra A B] [Algebra.IsIntegral A B],
    Function.Bijective (Ideal.Quotient.mk (Ideal.map (algebraMap A B) I)).idempotentMap

end Ideal

end
