/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Basic
public import ReasLib.RingTheory.Ideal.AssociatedPrime.Module
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Imports for associated-prime computations

This module re-exports exact-annihilator associated primes of modules, together
with the basic theory of ideals in quotient rings and of polynomials in one or
several variables. An exact associated prime is the annihilator of a module
element.
-/

@[expose] public section

noncomputable section

universe u

section

open MvPolynomial

end

section

open Polynomial

end

section

open MvPolynomial

end
