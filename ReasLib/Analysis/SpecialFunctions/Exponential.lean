/-
Copyright (c) 2026 Chenyi Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li
-/

module

public import Mathlib.Analysis.SpecialFunctions.Exponential

@[expose] public section

/-- Euler's number is the value of the real exponential function at one. -/
noncomputable def realEulerNumber : ℝ :=
  Real.exp 1

/-- Euler's number equals the sum of the reciprocal factorial series. -/
lemma realEulerNumber_eq_tsum :
    realEulerNumber = ∑' n : ℕ, (1 : ℝ) / (n.factorial : ℝ) := by
  rw [realEulerNumber, Real.exp_eq_exp_ℝ]
  simpa using
    congrArg (fun f : ℝ → ℝ => f 1) (NormedSpace.exp_eq_tsum_div (𝔸 := ℝ))
