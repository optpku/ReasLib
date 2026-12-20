/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Topology.Algebra.Ring.Real
public import ReasLib.Optimization.Algorithms.AlternatingMinimization.ExactStep
import Mathlib.Order.Filter.AtTopBot.Tendsto
import Mathlib.Topology.Constructions.SumProd

/-!
# Cycling in exact alternating minimization

For the objective `(x, y) ↦ x ^ 2`, exact minimization sets the first block
to zero and leaves every value of the second block optimal. Choosing zero
and one on alternate sweeps yields an exact trajectory whose two parity
subsequences have different limits.
-/

public section

open Filter

/-- For the objective `(x, y) ↦ x ^ 2`, ties in the flat second block allow exact sweeps
to alternate between `(0, 0)` and `(0, 1)` indefinitely. This sequence of legal iterates
has no limit. -/
theorem AlternatingMinimization.cycle_with_ties :
    let objective : ℝ × ℝ → ℝ := fun state ↦ state.1 ^ 2
    let iterates : ℕ → ℝ × ℝ := fun k ↦ (0, if k % 2 = 0 then 0 else 1)
    (∀ k : ℕ, iterates (k + 1) ∈ exactStep objective (iterates k)) ∧
      ¬ (∃ point, Filter.Tendsto iterates Filter.atTop (nhds point)) := by
  dsimp only
  constructor
  · -- The first block always minimizes the square; every second-block value is optimal.
    intro k
    refine (mem_exactStep_iff _ _ _).2 ⟨isMinOn_univ_iff.2 ?_, isMinOn_univ_iff.2 ?_⟩
    · intro candidate
      calc
        (0 : ℝ) ^ 2 = 0 := zero_pow (Nat.succ_ne_zero 1)
        _ ≤ candidate ^ 2 := sq_nonneg candidate
    · intro candidate
      exact le_rfl
  · -- Both parity subsequences would inherit the same second-coordinate limit.
    rintro ⟨point, hLimit⟩
    have hSecond : Tendsto (fun k : ℕ ↦ if k % 2 = 0 then (0 : ℝ) else 1)
        atTop (nhds point.2) :=
      (continuous_snd.tendsto point).comp hLimit
    have hCofinal (offset : ℕ) : Tendsto (fun k : ℕ ↦ 2 * k + offset) atTop atTop := by
      refine tendsto_atTop_mono (f := id) ?_ tendsto_id
      intro k
      dsimp only [id]
      omega
    have hZero : point.2 = 0 := by
      refine tendsto_nhds_unique_of_eventuallyEq (hSecond.comp (hCofinal 0)) tendsto_const_nhds ?_
      apply Filter.Eventually.of_forall
      intro k
      change (if (2 * k + 0) % 2 = 0 then (0 : ℝ) else 1) = 0
      have hParity : (2 * k + 0) % 2 = 0 := by omega
      exact ite_eq_left hParity
    have hOne : point.2 = 1 := by
      refine tendsto_nhds_unique_of_eventuallyEq (hSecond.comp (hCofinal 1)) tendsto_const_nhds ?_
      apply Filter.Eventually.of_forall
      intro k
      change (if (2 * k + 1) % 2 = 0 then (0 : ℝ) else 1) = 1
      have hParity : (2 * k + 1) % 2 ≠ 0 := by omega
      exact ite_eq_right hParity
    exact zero_ne_one (hZero.symm.trans hOne)
