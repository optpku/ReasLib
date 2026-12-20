/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.InverseProblems.ParameterChoice
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Order.Filter.Extr
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Order.LiminfLimsup

/-!
# Regularized output least squares

The objective adds a weighted penalty to half the squared discrepancy between
the predicted output and the datum. The minimizing-sequence formulation uses
squared residuals for varying forward maps, assuming they agree in norm with the
original residuals at the minimizers and at a common feasible reference point.

Comparison at that reference point bounds the residuals and penalties. When the
positive weights and squared data errors divided by those weights tend to zero,
the penalties stay bounded above, and a uniform lower penalty bound forces the
residuals to vanish.

## References

* Curtis R. Vogel, *Computational Methods for Inverse Problems* (2002), Chapter 6.
-/

public section

universe u v

namespace OutputLeastSquares

variable {Q : Type u} {Y : Type v} [NormedAddCommGroup Y]

/-- The regularized output least-squares objective for the forward map `F`, datum `d`,
penalty `J`, and real weight `α` is `q ↦ (1 / 2) * ‖F q - d‖ ^ 2 + α * J q`. -/
@[expose] noncomputable def objective (F : Q → Y) (d : Y) (J : Q → ℝ) (α : ℝ) :
    Q → ℝ :=
  fun q ↦ (1 / 2 : ℝ) * ‖F q - d‖ ^ 2 + α * J q

/-- At `q`, the objective is half the squared observation residual plus the weighted penalty. -/
@[simp] theorem objective_apply (F : Q → Y) (d : Y) (J : Q → ℝ) (α : ℝ) (q : Q) :
    objective F d J α q = (1 / 2 : ℝ) * ‖F q - d‖ ^ 2 + α * J q :=
  rfl

/-- An indexed output least-squares minimizing sequence uses positive regularization
parameters `α` in the vanishing regime for the data errors `δ`. Each objective `T n`
is a squared residual for `Fn n` plus a weighted penalty. Its residual norms agree
with those for `F` at `q n` and `qTrue`, and `δ n` is the residual norm at
`F qTrue`. The point `qTrue` belongs to each `C n`, and `q n` minimizes `T n` on `C n`. -/
structure MinimizingSequence
    (F : Q → Y) (Fn : ℕ → Q → Y) (T : ℕ → Q → ℝ) (C : ℕ → Set Q)
    (q : ℕ → Q) (d : ℕ → Y) (J : Q → ℝ) (α δ : ℕ → ℝ) (qTrue : Q) : Prop where
  /-- The asymptotic regime relating `α` and `δ`. -/
  regularization : ParameterChoice.VanishingRegime α δ
  /-- Each regularization parameter is strictly positive. -/
  alpha_pos (n : ℕ) : 0 < α n
  /-- The `n`-th objective is the residual-square-plus-penalty functional. -/
  objective_eq (n : ℕ) (x : Q) : T n x = ‖Fn n x - d n‖ ^ 2 + α n * J x
  /-- The displayed residual at `q n` agrees with the residual used in `T n`. -/
  q_residual_eq (n : ℕ) : ‖Fn n (q n) - d n‖ = ‖F (q n) - d n‖
  /-- The true datum residual computed with `Fn n` agrees with the displayed residual. -/
  qTrue_residual_eq (n : ℕ) : ‖Fn n qTrue - d n‖ = ‖F qTrue - d n‖
  /-- The data-error sequence records the true datum residuals. -/
  delta_eq (n : ℕ) : δ n = ‖F qTrue - d n‖
  /-- The distinguished point `qTrue` is feasible for every constraint set. -/
  qTrue_mem (n : ℕ) : qTrue ∈ C n
  /-- Each `q n` minimizes `T n` on `C n`. -/
  isMinOn (n : ℕ) : IsMinOn (T n) (C n) (q n)

set_option linter.defProp false in
/-- Construct a minimizing sequence from the vanishing regime and positivity of the
regularization parameters, the objective formula, the residual and data-error
equalities, feasibility of `qTrue`, and the minimizing property of each `q n`. -/
def MinimizingSequence.ofObjectiveAndMinimizers
    {F : Q → Y} {Fn : ℕ → Q → Y} {T : ℕ → Q → ℝ} {C : ℕ → Set Q}
    {q : ℕ → Q} {d : ℕ → Y} {J : Q → ℝ} {α δ : ℕ → ℝ} {qTrue : Q}
    (h_regularization : ParameterChoice.VanishingRegime α δ)
    (h_alpha_pos : (n : ℕ) → 0 < α n)
    (h_objective_eq : (n : ℕ) → (x : Q) → T n x = ‖Fn n x - d n‖ ^ 2 + α n * J x)
    (h_q_residual_eq : (n : ℕ) → ‖Fn n (q n) - d n‖ = ‖F (q n) - d n‖)
    (h_qTrue_residual_eq : (n : ℕ) → ‖Fn n qTrue - d n‖ = ‖F qTrue - d n‖)
    (h_delta_eq : (n : ℕ) → δ n = ‖F qTrue - d n‖)
    (h_qTrue_mem : (n : ℕ) → qTrue ∈ C n)
    (h_isMinOn : (n : ℕ) → IsMinOn (T n) (C n) (q n)) :
    MinimizingSequence F Fn T C q d J α δ qTrue :=
  { regularization := h_regularization
    alpha_pos := h_alpha_pos
    objective_eq := h_objective_eq
    q_residual_eq := h_q_residual_eq
    qTrue_residual_eq := h_qTrue_residual_eq
    delta_eq := h_delta_eq
    qTrue_mem := h_qTrue_mem
    isMinOn := h_isMinOn }

/-- In a minimizing sequence, the `n`-th objective value at `q n` does not exceed the one
at the distinguished feasible point `qTrue`. -/
theorem MinimizingSequence.objective_le_true
    {F : Q → Y} {Fn : ℕ → Q → Y} {T : ℕ → Q → ℝ} {C : ℕ → Set Q}
    {q : ℕ → Q} {d : ℕ → Y} {J : Q → ℝ} {α δ : ℕ → ℝ} {qTrue : Q}
    (h : MinimizingSequence F Fn T C q d J α δ qTrue) (n : ℕ) :
    T n (q n) ≤ T n qTrue :=
  (isMinOn_iff.mp (h.isMinOn n)) qTrue (h.qTrue_mem n)

open Filter
open scoped Topology

/-- If the penalty is nonnegative along a minimizing sequence, its squared residual
is bounded by the squared data error plus the positively weighted penalty at the
distinguished feasible point. -/
theorem MinimizingSequence.residual_sq_le_error_sq_add_penalty
    {F : Q → Y} {Fn : ℕ → Q → Y} {T : ℕ → Q → ℝ} {C : ℕ → Set Q}
    {q : ℕ → Q} {d : ℕ → Y} {J : Q → ℝ} {α δ : ℕ → ℝ} {qTrue : Q}
    (h : MinimizingSequence F Fn T C q d J α δ qTrue) (hJ_nonneg_q : ∀ n, 0 ≤ J (q n))
    (n : ℕ) :
    ‖F (q n) - d n‖ ^ 2 ≤ δ n ^ 2 + α n * J qTrue := by
  -- Rewrite the minimizing property as an inequality for the squared residual.
  have h_min := h.objective_le_true n
  simp only [h.objective_eq, h.q_residual_eq, h.qTrue_residual_eq] at h_min
  rw [← h.delta_eq n] at h_min
  -- Drop the nonnegative penalty term at `q n` from the left-hand side.
  have h_penalty_nonneg : 0 ≤ α n * J (q n) :=
    mul_nonneg (le_of_lt (h.alpha_pos n)) (hJ_nonneg_q n)
  exact le_trans (le_add_of_nonneg_right h_penalty_nonneg) h_min

/-- For a minimizing sequence with positive regularization weights, the vanishing
regime forces the squared data error to converge to zero. -/
theorem MinimizingSequence.tendsto_error_sq_zero
    {F : Q → Y} {Fn : ℕ → Q → Y} {T : ℕ → Q → ℝ} {C : ℕ → Set Q}
    {q : ℕ → Q} {d : ℕ → Y} {J : Q → ℝ} {α δ : ℕ → ℝ} {qTrue : Q}
    (h : MinimizingSequence F Fn T C q d J α δ qTrue) :
    Tendsto (fun n ↦ δ n ^ 2) atTop (𝓝 0) := by
  -- Multiply the two asymptotic assumptions to recover the unsplit error term.
  have h_product :
      Tendsto (fun n ↦ (δ n ^ 2 / α n) * α n) atTop (𝓝 (0 * 0)) :=
    h.regularization.tendstoErrorSqDivAlpha.mul h.regularization.tendstoAlpha
  -- Positivity of `α n` turns the product back into `δ n ^ 2`.
  have h_rewrite : (fun n ↦ (δ n ^ 2 / α n) * α n) = fun n ↦ δ n ^ 2 := by
    funext n
    exact div_mul_cancel₀ _ (h.alpha_pos n).ne'
  simpa [h_rewrite] using h_product

/-- For a minimizing sequence, the penalty at each iterate is bounded by the penalty
at the distinguished feasible point plus the squared data error divided by the
positive regularization weight. -/
theorem MinimizingSequence.penalty_le_error_sq_div_add_penalty
    {F : Q → Y} {Fn : ℕ → Q → Y} {T : ℕ → Q → ℝ} {C : ℕ → Set Q}
    {q : ℕ → Q} {d : ℕ → Y} {J : Q → ℝ} {α δ : ℕ → ℝ} {qTrue : Q}
    (h : MinimizingSequence F Fn T C q d J α δ qTrue) (n : ℕ) :
    J (q n) ≤ δ n ^ 2 / α n + J qTrue := by
  -- Rewrite the minimizing property as an inequality on residual and penalty terms.
  have h_min := h.objective_le_true n
  simp only [h.objective_eq, h.q_residual_eq, h.qTrue_residual_eq] at h_min
  rw [← h.delta_eq n] at h_min
  -- Drop the nonnegative residual square before dividing by the positive parameter `α n`.
  have h_residual_nonneg : 0 ≤ ‖F (q n) - d n‖ ^ 2 := sq_nonneg _
  have h_alpha_mul :
      α n * J (q n) ≤ δ n ^ 2 + α n * J qTrue := by
    exact le_trans (le_add_of_nonneg_left h_residual_nonneg) h_min
  have h_div :
      J (q n) ≤ (δ n ^ 2 + α n * J qTrue) / α n := by
    exact (le_div_iff₀ (h.alpha_pos n)).2 (by simpa [mul_comm] using h_alpha_mul)
  calc
    J (q n) ≤ (δ n ^ 2 + α n * J qTrue) / α n := h_div
    _ = δ n ^ 2 / α n + J qTrue := by
      rw [add_div, mul_div_cancel_left₀]
      exact (h.alpha_pos n).ne'

/-- In the positive-weight vanishing regime, the residual norms of a minimizing
sequence with nonnegative penalty along its iterates converge to zero. The
minimizing-sequence hypotheses identify these norms with the residual norms
in the stagewise objectives. -/
theorem MinimizingSequence.tendsto_residual_zero
    {F : Q → Y} {Fn : ℕ → Q → Y} {T : ℕ → Q → ℝ} {C : ℕ → Set Q}
    {q : ℕ → Q} {d : ℕ → Y} {J : Q → ℝ} {α δ : ℕ → ℝ} {qTrue : Q}
    (h : MinimizingSequence F Fn T C q d J α δ qTrue) (hJ_nonneg_q : ∀ n, 0 ≤ J (q n)) :
    Tendsto (fun n ↦ ‖F (q n) - d n‖) atTop (𝓝 0) := by
  -- Squeeze the squared residual by the direct estimate coming from the minimizing property.
  have h_truePenalty :
      Tendsto (fun n ↦ α n * J qTrue) atTop (𝓝 0) := by
    simpa using h.regularization.tendstoAlpha.mul_const (J qTrue)
  have h_upper :
      Tendsto (fun n ↦ δ n ^ 2 + α n * J qTrue) atTop (𝓝 0) := by
    simpa using h.tendsto_error_sq_zero.add h_truePenalty
  have h_sq :
      Tendsto (fun n ↦ ‖F (q n) - d n‖ ^ 2) atTop (𝓝 0) := by
    -- The upper bound tends to `0`, so the squared residual does as well.
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_upper ?_ ?_
    · exact fun n ↦ sq_nonneg _
    · exact h.residual_sq_le_error_sq_add_penalty hJ_nonneg_q
  -- Apply `sqrt` to pass from the squared residual to the residual itself.
  simpa [Real.sqrt_sq (norm_nonneg _)] using h_sq.sqrt

section

variable {F : Q → Y} {Fn : ℕ → Q → Y} {T : ℕ → Q → ℝ}
variable {C : ℕ → Set Q} {q : ℕ → Q} {d : ℕ → Y} {J : Q → ℝ}
variable {α δ : ℕ → ℝ} {qTrue : Q}

/-- Along a minimizing sequence, the penalty values `J (q n)` are bounded above because the
squared data errors divided by the positive regularization weights converge to zero. -/
theorem MinimizingSequence.bddAbove_penalty_range
    (hMin : MinimizingSequence F Fn T C q d J α δ qTrue) :
    BddAbove (Set.range fun n ↦ J (q n)) := by
  -- Bound the error-ratio term first and then absorb the fixed penalty at `qTrue`.
  rcases hMin.regularization.tendstoErrorSqDivAlpha.bddAbove_range with ⟨A, hA⟩
  refine ⟨A + J qTrue, ?_⟩
  rintro _ ⟨n, rfl⟩
  calc
    J (q n) ≤ δ n ^ 2 / α n + J qTrue :=
      hMin.penalty_le_error_sq_div_add_penalty n
    _ ≤ A + J qTrue := add_le_add_left (hA (Set.mem_range_self n)) _

/-- For a minimizing sequence in the vanishing regularization regime, a uniform lower bound
on the penalty values `J (q n)` implies that the residual norms `‖F (q n) - d n‖` tend to zero. -/
theorem MinimizingSequence.tendsto_residual_zero_of_penalty_bddBelow
    (hMin : MinimizingSequence F Fn T C q d J α δ qTrue)
    (hJ_lower : ∃ m, ∀ n, m ≤ J (q n)) :
    Tendsto (fun n ↦ ‖F (q n) - d n‖) atTop (𝓝 0) := by
  rcases hJ_lower with ⟨m, hm⟩
  have h_truePenalty :
      Tendsto (fun n ↦ α n * (J qTrue - m)) atTop (𝓝 0) := by
    simpa using hMin.regularization.tendstoAlpha.mul_const (J qTrue - m)
  have h_upper :
      Tendsto (fun n ↦ δ n ^ 2 + α n * (J qTrue - m)) atTop (𝓝 0) := by
    simpa using
      hMin.tendsto_error_sq_zero.add h_truePenalty
  have h_sq_upper :
      ∀ n, ‖F (q n) - d n‖ ^ 2 ≤ δ n ^ 2 + α n * (J qTrue - m) := by
    intro n
    -- Rewrite the minimizing property and then substitute the lower bound `m ≤ J (q n)`.
    have h_min := hMin.objective_le_true n
    simp only [hMin.objective_eq, hMin.q_residual_eq, hMin.qTrue_residual_eq] at h_min
    rw [← hMin.delta_eq n] at h_min
    have h_scaled : α n * m ≤ α n * J (q n) :=
      mul_le_mul_of_nonneg_left (hm n) (hMin.alpha_pos n).le
    rw [mul_sub, ← add_sub_assoc, le_sub_iff_add_le]
    exact (add_le_add_right h_scaled _).trans h_min
  have h_sq :
      Tendsto (fun n ↦ ‖F (q n) - d n‖ ^ 2) atTop (𝓝 0) := by
    -- Squeeze the squared residual between `0` and the upper bound that tends to `0`.
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_upper ?_ h_sq_upper
    intro n
    exact sq_nonneg _
  -- Apply `sqrt` to recover convergence of the residual itself.
  simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using h_sq.sqrt

end

end OutputLeastSquares
