/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Basic
public import ReasLib.RingTheory.Ideal.AssociatedPrime.Module

/-!
# Multivariate polynomial rings and associated primes

This module re-exports basic constructions for multivariate polynomial rings and
quotients by ideals. It also re-exports the theory of exact associated primes of
modules, where a prime is witnessed by an element whose annihilator equals that prime.
-/

@[expose] public section

universe u

open MvPolynomial

