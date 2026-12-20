/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Normed.Group.Constructions

/-!
# Restricted analytic symbols

A restricted analytic symbol is a function on the closed cube
`[-1, 1]^n` represented there by a real multilinear power series centered
at zero with sup-norm radius of convergence greater than one. Any function
with such an expansion on a ball of radius greater than one restricts to
a symbol. In arity zero this gives a symbol for each real constant.
-/

@[expose] public section

open scoped ENNReal

namespace RestrictedAnalytic

/-- The closed unit cube, in the finite-product sup norm. -/
def cube (arity : ℕ) : Set (Fin arity → ℝ) := {point | ‖point‖ ≤ 1}

/-- The cube condition holds exactly when it holds coordinatewise. -/
lemma mem_cube_iff {arity : ℕ} {point : Fin arity → ℝ} :
    point ∈ cube arity ↔ ∀ index, -1 ≤ point index ∧ point index ≤ 1 := by
  -- The nonnegative bound works also for the empty tuple.
  exact (pi_norm_le_iff_of_nonneg zero_le_one).trans
    (forall_congr' fun index ↦ by rw [Real.norm_eq_abs, abs_le])

/-- A symbol is the restriction to the cube of a power series
with radius strictly greater than one in the sup norm. -/
def Symbol (arity : ℕ) :=
  {function : cube arity → ℝ //
    ∃ series : FormalMultilinearSeries ℝ (Fin arity → ℝ) ℝ,
      1 < series.radius ∧ ∀ point, function point = series.sum point.val}

/-- A power series expansion on a larger ball gives a symbol. -/
lemma exists_symbol_of_hasFPowerSeriesOnBall {arity : ℕ} {function : (Fin arity → ℝ) → ℝ}
    {series : FormalMultilinearSeries ℝ (Fin arity → ℝ) ℝ} {radius : ℝ≥0∞}
    (expansion : HasFPowerSeriesOnBall function series 0 radius) (large : 1 < radius) :
    ∃ symbol : Symbol arity, ∀ point : cube arity, symbol.val point = function point.val := by
  -- Every point of the closed cube is strictly inside the expansion ball.
  refine ⟨⟨fun point ↦ function point.val, series, large.trans_le expansion.r_le, ?_⟩, fun _ ↦ rfl⟩
  intro point
  have bound : ‖point.val‖ₑ ≤ 1 := by
    rw [← ofReal_norm]
    exact_mod_cast ENNReal.ofReal_le_ofReal point.property
  have inside : point.val ∈ Metric.eball (0 : Fin arity → ℝ) radius := by
    rw [Metric.mem_eball, edist_zero_right]
    exact bound.trans_lt large
  simpa only [zero_add] using expansion.sum inside

/-- Each real constant is a nullary restricted analytic symbol. -/
lemma exists_constantSymbol (value : ℝ) :
    ∃ symbol : Symbol 0, ∀ point : cube 0, symbol.val point = value := by
  -- The constant power series has infinite radius of convergence.
  exact exists_symbol_of_hasFPowerSeriesOnBall
    (hasFPowerSeriesOnBall_const (𝕜 := ℝ) (c := value) (e := (0 : Fin 0 → ℝ))) ENNReal.one_lt_top

/-- The nullary restricted series symbol chosen for a real constant. -/
noncomputable def constantSymbol (value : ℝ) : Symbol 0 := (exists_constantSymbol value).choose

end RestrictedAnalytic
