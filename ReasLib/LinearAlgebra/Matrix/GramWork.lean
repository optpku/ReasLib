/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Data.Nat.Basic

/-!
# Work bound for a Frobenius Gram matrix

`Matrix.gramWork` models the work of forming the Frobenius Gram matrix of
`p` coefficient matrices of size `n × n` and inverting it. The model assigns
`p^2 * n^2` to formation and `p^3` to inversion. Under the size condition
`p < n * (n + 1) / 2`, the inversion term is at most the formation term,
so the total is bounded by twice the formation cost.
-/

public section

namespace Matrix

/-- The dimension-only work model for forming the Frobenius Gram matrix of `p` coefficient
matrices of size `n × n` and then inverting the Gram matrix. -/
@[expose] def gramWork (n p : ℕ) : ℕ :=
  p ^ 2 * n ^ 2 + p ^ 3

/-- The Gram work model is the sum of the formation cost `p^2 n^2` and inversion cost `p^3`. -/
theorem gramWork_eq (n p : ℕ) :
    gramWork n p = p ^ 2 * n ^ 2 + p ^ 3 :=
  rfl

/-- The strict triangular size condition `p < n (n + 1) / 2` implies `p ≤ n^2`. -/
private lemma lt_triangular_half_implies_le_square
    {n p : ℕ} (hpn : p < n * (n + 1) / 2) :
    p ≤ n ^ 2 := by
  -- The triangular-number hypothesis rules out the degenerate case `n = 0`.
  have hn : 1 ≤ n := by
    by_cases h0 : n = 0
    · subst h0
      simp at hpn
    · exact Nat.succ_le_of_lt (Nat.pos_of_ne_zero h0)
  -- Replace `n + 1` by the larger factor `2n`, then cancel the division by `2`.
  calc
    p ≤ n * (n + 1) / 2 := Nat.le_of_lt hpn
    _ ≤ n * (2 * n) / 2 := by
      have hn_two : n + 1 ≤ 2 * n := by
        rw [Nat.two_mul]
        exact Nat.add_le_add_left hn n
      exact Nat.div_le_div_right (Nat.mul_le_mul_left n hn_two)
    _ = n ^ 2 := by
      simpa [Nat.pow_two, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using
        (Nat.mul_div_right (n * n) (show 0 < 2 by decide))

/-- If `p ≤ n^2`, the cubic inversion cost `p^3` is at most the formation cost `p^2 n^2`. -/
private lemma cube_term_le_quadratic_term_of_le_square
    {n p : ℕ} (hp : p ≤ n ^ 2) :
    p ^ 3 ≤ p ^ 2 * n ^ 2 := by
  rw [show p ^ 3 = p ^ 2 * p from Nat.pow_succ p 2]
  exact Nat.mul_le_mul_left (p ^ 2) hp

/-- If `p < n (n + 1) / 2`, the work of forming and inverting the Frobenius Gram matrix
in the dimension-only model is at most twice the formation cost `p^2 n^2`. -/
theorem gramWork_le_two_mul
    {n p : ℕ} (hpn : p < n * (n + 1) / 2) :
    gramWork n p ≤ 2 * (p ^ 2 * n ^ 2) := by
  -- Expand the cost model to isolate the quadratic and cubic contributions.
  rw [gramWork_eq]
  -- The admissible regime bounds `p` by `n^2`, so the cubic term can be absorbed.
  have hp_sq : p ≤ n ^ 2 := lt_triangular_half_implies_le_square hpn
  have hcubic : p ^ 3 ≤ p ^ 2 * n ^ 2 := cube_term_le_quadratic_term_of_le_square hp_sq
  -- After replacing `p^3` by the same quadratic scale, only a factor `2` remains.
  calc
    p ^ 2 * n ^ 2 + p ^ 3 ≤ p ^ 2 * n ^ 2 + p ^ 2 * n ^ 2 :=
      Nat.add_le_add_left hcubic (p ^ 2 * n ^ 2)
    _ = 2 * (p ^ 2 * n ^ 2) := by rw [Nat.two_mul]

/-- Under the size condition `p < n (n + 1) / 2`, the modeled work of forming and inverting
the Frobenius Gram matrix is bounded by a natural constant times `p^2 n^2`. -/
theorem gramWork_has_quadratic_bound
    {n p : ℕ} (hpn : p < n * (n + 1) / 2) :
    ∃ C : ℕ, gramWork n p ≤ C * (p ^ 2 * n ^ 2) := by
  -- Package the explicit quadratic bound with the witness constant `C = 2`.
  refine ⟨2, ?_⟩
  exact gramWork_le_two_mul hpn

end Matrix
