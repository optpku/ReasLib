/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.Polynomial.Monic

/-!
# Multivariate polynomials and univariate monicity

This module re-exports the basic theory of multivariate polynomial rings, including
variables, monomials, and coefficients. It also re-exports the theory of monic univariate
polynomials, including preservation of monicity under products, powers, and coefficient maps.
-/

@[expose] public section

open scoped BigOperators

universe u

