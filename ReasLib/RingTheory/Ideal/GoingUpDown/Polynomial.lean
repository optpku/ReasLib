/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Topology.Inseparable
public import Mathlib.RingTheory.Ideal.GoingDown
public import Mathlib.Algebra.Polynomial.Bivariate

/-!
# Going down and bivariate polynomial imports

This module re-exports going down for prime ideals and the topology of
specialization and inseparability. It also re-exports bivariate polynomials
as iterated polynomial rings, including evaluation in both variables.
-/

@[expose] public section

noncomputable section

open PrimeSpectrum Polynomial
open scoped Polynomial.Bivariate

universe u

namespace GoingUpDown.Polynomial

end GoingUpDown.Polynomial
