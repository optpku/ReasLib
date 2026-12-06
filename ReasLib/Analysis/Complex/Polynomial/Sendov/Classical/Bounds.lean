/-
Copyright (c) 2026 Terence Tao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, Terence Tao, sendov
ReasBook module-path adaptation: Chengliang Tan.
-/

module

public import ReasLib.Analysis.Complex.Polynomial.Sendov.Classical.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bounds for the classical Sendov reduction

Feasibility and endpoint identities give bounds on the normalized quadratic.
These bounds complement the comparison of the numerical quantity with an upper bound on its
interval integral.
-/

public section

namespace Sendov.Classical

variable {n : ℕ} {α t : ℝ}

/-- The real degree shift `M n = (n : ℝ) - 1` is positive for `2 ≤ n`. -/
lemma M_pos (hn : 2 ≤ n) : 0 < M n := by
  have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  simp only [M]
  linarith

/-- The denominator `3 + α` is positive for nonnegative real `α`. -/
lemma three_add_pos (hα : 0 ≤ α) : (0 : ℝ) < 3 + α := by linarith

/-- The quadratic `Q n α t` is the square of `1 - c n α * t` plus
`t ^ 2` weighted by the feasibility gap `A n α - c n α ^ 2`. -/
lemma Q_eq (n : ℕ) (α t : ℝ) :
    Q n α t = (1 - c n α * t) ^ 2 + (A n α - c n α ^ 2) * t ^ 2 := by
  simp only [Q]
  ring

/-- The feasibility inequality `c n α ^ 2 ≤ A n α` forces the squared-radius
coefficient `A n α` to be nonnegative. -/
lemma A_nonneg (hfeas : c n α ^ 2 ≤ A n α) : 0 ≤ A n α :=
  le_trans (sq_nonneg _) hfeas

/-- For `2 ≤ n`, feasibility bounds `α` by `M n / 2 = (n - 1) / 2` in ℝ,
since it forces `A n α = 1 - 2 * α / M n` to be nonnegative. -/
lemma alpha_le_half_M (hn : 2 ≤ n) (hfeas : c n α ^ 2 ≤ A n α) : α ≤ M n / 2 := by
  have hM : 0 < M n := M_pos hn
  have hA : 0 ≤ A n α := A_nonneg hfeas
  rw [A] at hA
  have h : 2 * α / M n ≤ 1 := by linarith
  rw [div_le_one hM] at h
  linarith

/-- Under the feasibility inequality `c n α ^ 2 ≤ A n α`, the completed-square
expression for `Q n α t` is nonnegative for every real `t`. -/
lemma Q_nonneg (hfeas : c n α ^ 2 ≤ A n α) (t : ℝ) : 0 ≤ Q n α t := by
  rw [Q_eq]
  exact add_nonneg (sq_nonneg _) (mul_nonneg (by linarith) (sq_nonneg _))

/-- For `2 ≤ n` and `0 ≤ α`, the normalized quadratic at `t = 1` equals
`α / (3 + α)`. -/
lemma Q_one (hn : 2 ≤ n) (hα : 0 ≤ α) : Q n α 1 = α / (3 + α) := by
  have hM : M n ≠ 0 := (M_pos hn).ne'
  have h3 : (3 : ℝ) + α ≠ 0 := (three_add_pos hα).ne'
  simp only [Q, c, A]
  field_simp
  ring

/-- For `2 ≤ n`, `0 ≤ α`, and `0 ≤ c n α`, the quadratic `Q n α t` is at most
`1` on `[0, 1]`. The bound at `t = 1` gives `A n α ≤ 2 * c n α`. In the factorization
`Q n α t - 1 = t * (A n α * t - 2 * c n α)`, the term `A n α * t` is bounded by
`A n α` when `A n α ≥ 0` and by zero when `A n α ≤ 0`. -/
lemma Q_le_one (hn : 2 ≤ n) (hα : 0 ≤ α) (hc : 0 ≤ c n α)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : Q n α t ≤ 1 := by
  have hB : Q n α 1 ≤ 1 := by
    rw [Q_one hn hα, div_le_one (three_add_pos hα)]
    linarith
  have hAc : A n α - 2 * c n α ≤ 0 := by
    simp only [Q] at hB
    linarith
  have h5 : A n α * t - 2 * c n α ≤ 0 := by
    rcases le_total 0 (A n α) with h | h
    · nlinarith [mul_le_of_le_one_right h ht1]
    · nlinarith [mul_nonneg ht0 (neg_nonneg.2 h)]
  simp only [Q]
  nlinarith [mul_nonneg ht0 (neg_nonneg.2 h5)]

/-- If `2 ≤ n` and `0 ≤ α ≤ M n / 2`, then `c n α` is positive. The
half-degree bound gives `c n α ≥ (1 - α / (3 + α)) / 2 > 0`. -/
lemma c_pos_of_le_half_M (hn : 2 ≤ n) (hα : 0 ≤ α) (hhalf : α ≤ M n / 2) : 0 < c n α := by
  have hM : 0 < M n := M_pos hn
  have h3 : (0 : ℝ) < 3 + α := three_add_pos hα
  have h1 : α / M n ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hM (by norm_num)]
    linarith
  have h2 : α / (2 * (3 + α)) < 1 / 2 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith
  simp only [c]
  linarith

/-- For every degree `n` and parameter `α`, the integrand `t ↦ t ^ 3 * Q n α t ^ e`
is continuous on ℝ when `e` is nonnegative, hence interval integrable. -/
lemma continuous_rpow_integrand (n : ℕ) (α : ℝ) {e : ℝ} (he : 0 ≤ e) :
    Continuous fun t : ℝ => t ^ 3 * Q n α t ^ e := by
  have hQ : Continuous fun t : ℝ => Q n α t := by
    simp only [Q]
    fun_prop
  have h3 : Continuous fun t : ℝ => t ^ 3 := by fun_prop
  exact h3.mul ((Real.continuous_rpow_const he).comp hQ)

/-- For `2 ≤ n` and `0 ≤ α`, an upper bound `J` on the interval integral
in `R n α` gives the corresponding upper bound on `R n α` by multiplication with
the nonnegative integral coefficient. -/
lemma R_le_of_integral_le (hn : 2 ≤ n) (hα : 0 ≤ α) {J : ℝ}
    (hJ : (∫ t in (0 : ℝ)..1, t ^ 3 * Q n α t ^ (((n : ℝ) - 4) / 2)) ≤ J) :
    R n α ≤ 1 / 6 + 1 / (4 * (3 + α)) + 1 / (2 * M n) + 1 / (4 * M n * (3 + α)) +
      A n α ^ 2 * n * M n * ((n : ℝ) - 2) / (4 * (3 + α)) * J := by
  have h3 : (0 : ℝ) < 3 + α := three_add_pos hα
  have hn2 : (0 : ℝ) ≤ (n : ℝ) - 2 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hcoef : 0 ≤ A n α ^ 2 * n * M n * ((n : ℝ) - 2) / (4 * (3 + α)) :=
    div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (Nat.cast_nonneg n))
      (M_pos hn).le) hn2) (by linarith)
  rw [R]
  have := mul_le_mul_of_nonneg_left hJ hcoef
  linarith

end Sendov.Classical
