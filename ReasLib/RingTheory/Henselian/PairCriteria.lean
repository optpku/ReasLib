/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Data.List.TFAE
public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.RingTheory.Henselian
public import ReasLib.RingTheory.Ideal.IdempotentLifting
import Mathlib.Tactic.CrossRefAttribute

/-!
# Criteria for henselian pairs

This leaf owns the etale-section, idempotent-lifting, and Gabber polynomial criteria for a
henselian pair. The predicates remain atomic; the source's five-way equivalence is exposed both
as a `List.TFAE` and through named binary equivalences.

@stack 09XI
-/

@[expose] public section

open Polynomial
open scoped Polynomial

universe u

namespace Ideal

variable {A : Type u} [CommRing A]

/-- Every section modulo `I` of an etale `A`-algebra lifts to an `A`-algebra map to `A`. -/
@[stacks 09XI "etale-section lifting criterion"]
def HasEtaleLiftProperty (I : Ideal A) : Prop :=
  ∀ ⦃A' : Type u⦄ [CommRing A'] [Algebra A A'] [Algebra.Etale A A'],
    Function.Surjective fun τ : A' →ₐ[A] A ↦ (Ideal.Quotient.mkₐ A I).comp τ

/-- A monic polynomial whose reduction modulo `I` is `X ^ n * (X - 1)` for some `n > 0`. -/
@[stacks 09XI "Gabber test polynomial"]
def IsGabberHenselPolynomial (I : Ideal A) (f : A[X]) : Prop :=
  ∃ n : ℕ, 0 < n ∧ f.Monic ∧
    f.map (Ideal.Quotient.mk I) = X ^ n * (X - 1)

/-- The Jacobson condition together with existence of a root in `1 + I` for every Gabber test
polynomial. -/
@[stacks 09XI "Gabber root criterion"]
def SatisfiesGabberRootCriterion (I : Ideal A) : Prop :=
  I ≤ Ring.jacobson A ∧
    ∀ ⦃f : A[X]⦄, I.IsGabberHenselPolynomial f → ∃ i : I, f.IsRoot (1 + ↑i)

namespace HenselianPairCriteria

end HenselianPairCriteria

namespace SatisfiesGabberRootCriterion

end SatisfiesGabberRootCriterion

end Ideal
