/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.RingTheory.MvPowerSeries.Basic

public section

universe u v

namespace MvPowerSeries

/-- The coefficient function of formal differentiation with respect to `X i`. -/
private noncomputable def partialDerivFun {k : Type u} [CommSemiring k] {σ : Type v}
    (i : σ) (f : MvPowerSeries σ k) : MvPowerSeries σ k :=
  fun n ↦ (n i + 1) • coeff (n + Finsupp.single i 1) f

end MvPowerSeries
