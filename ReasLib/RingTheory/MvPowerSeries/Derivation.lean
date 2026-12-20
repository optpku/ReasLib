/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.RingTheory.MvPowerSeries.Basic

/-!
# Coefficients of formal partial derivatives

This module defines the coefficient formula for formal partial
differentiation of a multivariate power series over a commutative semiring.
For differentiation in variable `i`, the coefficient at a multi-index `n`
is obtained from the coefficient at `n + Finsupp.single i 1` by multiplying
by the natural number `n i + 1`.
-/

public section

universe u v

namespace MvPowerSeries

/-- The coefficient function of formal differentiation with respect to `X i`. -/
private noncomputable def partialDerivFun {k : Type u} [CommSemiring k] {σ : Type v}
    (i : σ) (f : MvPowerSeries σ k) : MvPowerSeries σ k :=
  fun n ↦ (n i + 1) • coeff (n + Finsupp.single i 1) f

end MvPowerSeries
