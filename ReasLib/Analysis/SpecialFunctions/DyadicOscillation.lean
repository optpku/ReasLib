/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Int.Log
public import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# An alternating function on dyadic shells

The binary ceiling logarithm of `1 / |x|` selects an alternating affine
formula on each nonzero dyadic shell of `[-1, 1]`. The function is symmetric
under reflection and is zero at the origin and outside the interval.
It equals `1 / 4 - 3 * x` on `[1 / 2, 1)` and takes the value `5 / 2` at
`1`. The resulting jump rules out a Lipschitz bound on the closed interval.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*
  (2006), Chapter 14.
-/

noncomputable section

namespace Real.DyadicOscillation

/-- The closed interval `[-1, 1]` on which the dyadic oscillation is defined before zero extension. -/
@[expose] public def domain : Set ℝ :=
  Set.Icc (-1 : ℝ) 1

/-- The dyadic shell index is the binary ceiling logarithm of `|x|⁻¹`, selecting the affine
branch at each nonzero argument. -/
@[expose] public def index (x : ℝ) : ℤ :=
  Int.clog 2 |x|⁻¹

/-- The alternating affine branch at a nonzero argument is
`(-1)^(k + 1) * (1 / 2^(k + 1) - 3 * |x|)`, where `k = index x`. -/
@[expose] public def nonzeroValue (x : ℝ) : ℝ :=
  let k := index x
  ((-1 : ℝ) ^ (k + 1)) * (((2 : ℝ) ^ (-(k + 1))) - 3 * |x|)

/-- The dyadic oscillation evaluates the alternating affine branch through `|x|` on the
nonzero points of `[-1, 1]` and is zero at the origin and outside the interval. -/
@[expose] public def eval (x : ℝ) : ℝ :=
  by
    classical
    exact
      if x ∈ domain then
        if x = 0 then 0 else nonzeroValue x
      else
        0

/-- The binary ceiling-log index is `1` on the first positive dyadic shell `[1 / 2, 1)`. -/
private lemma index_eq_one_of_mem_firstShell {x : ℝ}
    (hx : x ∈ Set.Ico (1 / 2 : ℝ) 1) :
    index x = 1 := by
  have hx_pos : 0 < x := by
    linarith [hx.1]
  have h_one_lt_inv : 1 < x⁻¹ := by
    exact (one_lt_inv₀ hx_pos).2 hx.2
  have h_inv_le_two : x⁻¹ ≤ (2 : ℝ) := by
    have h_half_pos : (0 : ℝ) < 1 / 2 := by
      norm_num
    have h_inv_le_half_inv : x⁻¹ ≤ (1 / 2 : ℝ)⁻¹ := by
      exact (inv_le_inv₀ hx_pos h_half_pos).2 hx.1
    simpa using h_inv_le_half_inv
  have hceil : ⌈x⁻¹⌉₊ = 2 := by
    exact
      (Nat.ceil_eq_iff (by norm_num : (2 : ℕ) ≠ 0)).2
        ⟨by simpa using h_one_lt_inv, h_inv_le_two⟩
  -- Reduce the shell index to the ceiling of `x⁻¹`, then evaluate that ceiling on this shell.
  calc
    index x = Int.clog 2 x⁻¹ := by
      simp [index, abs_of_pos hx_pos]
    _ = Nat.clog 2 ⌈x⁻¹⌉₊ := by
      rw [Int.clog_of_one_le_right 2 h_one_lt_inv.le]
    _ = 1 := by
      rw [hceil]
      norm_num [Nat.clog_eq_one (by norm_num : 2 ≤ (2 : ℕ)) (by norm_num : (2 : ℕ) ≤ 2)]

/-- On the first positive dyadic shell `[1 / 2, 1)`, the dyadic oscillation is `1 / 4 - 3x`. -/
public lemma eval_eq_of_mem_firstShell {x : ℝ}
    (hx : x ∈ Set.Ico (1 / 2 : ℝ) 1) :
    eval x = (1 / 4 : ℝ) - 3 * x := by
  have hx_mem : x ∈ domain := by
    constructor
    · linarith [hx.1]
    · exact hx.2.le
  have hx_ne : x ≠ 0 := by
    linarith [hx.1]
  have hx_pos : 0 < x := by
    linarith [hx.1]
  have hindex : index x = 1 :=
    index_eq_one_of_mem_firstShell hx
  -- Use the shell index to evaluate the branch at `k = 1`.
  rw [eval, ite_eq_left hx_mem, ite_eq_right hx_ne]
  simp [nonzeroValue, hindex, abs_of_pos hx_pos]
  norm_num

/-- The dyadic oscillation takes the value `5 / 2` at the right endpoint `1`. -/
public lemma eval_one :
    eval 1 = 5 / 2 := by
  have h_mem : (1 : ℝ) ∈ domain := by
    simp [domain]
  have h_ne : (1 : ℝ) ≠ 0 := by
    norm_num
  -- At `x = 1`, the ceiling-log index collapses to `0`, which determines the branch.
  rw [eval, ite_eq_left h_mem, ite_eq_right h_ne]
  simp [nonzeroValue, index, Int.clog_one_right]
  norm_num

/-- The dyadic oscillation has equal values at `x` and `-x` when both lie in the domain
and `x ≠ 0`, since the branch depends only on `|x|`. -/
private lemma eval_neg_eq_of_mem_domain {x : ℝ}
    (hx : x ∈ domain)
    (hnegx : -x ∈ domain)
    (hx_ne : x ≠ 0) :
    eval (-x) = eval x := by
  have hnegx_ne : -x ≠ 0 := by
    exact neg_ne_zero.mpr hx_ne
  -- Both evaluations reduce to the same nonzero branch after `abs_neg`.
  rw [eval, ite_eq_left hnegx, ite_eq_right hnegx_ne]
  rw [eval, ite_eq_left hx, ite_eq_right hx_ne]
  simp [nonzeroValue, index, abs_neg]

/-- The dyadic oscillation has no Lipschitz bound on `[-1, 1]` because it jumps at `1`. -/
public theorem not_lipschitzOn :
    ¬ ∃ K : NNReal, LipschitzOnWith K eval domain := by
  rintro ⟨K, hK⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (4 * (K : ℝ) / 15)
  set x : ℝ := 1 - 1 / ((n : ℝ) + 2) with hx_def
  have hx_shell : x ∈ Set.Ico (1 / 2 : ℝ) 1 := by
    constructor
    · -- The explicit test points approach `1` from the left while staying in the first shell.
      have h_two_le : (2 : ℝ) ≤ (n : ℝ) + 2 := by
        have h_n_nonneg : (0 : ℝ) ≤ n := by
          exact_mod_cast Nat.zero_le n
        nlinarith
      have h_frac_le_half : 1 / ((n : ℝ) + 2) ≤ (1 / 2 : ℝ) := by
        exact one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) h_two_le
      rw [hx_def]
      nlinarith
    · have h_frac_pos : 0 < 1 / ((n : ℝ) + 2) := by
        positivity
      rw [hx_def]
      nlinarith
  have hx_mem : x ∈ domain := by
    constructor
    · linarith [hx_shell.1]
    · exact hx_shell.2.le
  have h_one_mem : (1 : ℝ) ∈ domain := by
    simp [domain]
  have h_lower : (15 / 4 : ℝ) ≤
      |eval x - eval 1| := by
    -- The jump between the left-shell affine branch and the endpoint value stays uniformly large.
    rw [eval_eq_of_mem_firstShell hx_shell, eval_one, hx_def]
    have h_two_le : (2 : ℝ) ≤ (n : ℝ) + 2 := by
      have h_n_nonneg : (0 : ℝ) ≤ n := by
        exact_mod_cast Nat.zero_le n
      nlinarith
    have h_frac_le_half : 1 / ((n : ℝ) + 2) ≤ (1 / 2 : ℝ) := by
      exact one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) h_two_le
    have h_neg :
        1 / 4 - 3 * (1 - 1 / ((n : ℝ) + 2)) - 5 / 2 < 0 := by
      nlinarith
    rw [abs_of_neg h_neg]
    nlinarith
  have h_dist_x_one : dist x 1 = 1 / ((n : ℝ) + 2) := by
    -- The test points are exactly `1 / (n + 2)` away from the endpoint `1`.
    rw [Real.dist_eq, hx_def]
    have h_frac_pos : 0 < 1 / ((n : ℝ) + 2) := by
      positivity
    have h_sub_neg : 1 - 1 / ((n : ℝ) + 2) - 1 < 0 := by
      nlinarith
    rw [abs_of_neg h_sub_neg]
    ring
  have h_upper :
      |eval x - eval 1| ≤
        (K : ℝ) / ((n : ℝ) + 2) := by
    -- The assumed Lipschitz estimate bounds the same difference by the endpoint distance.
    calc
      |eval x - eval 1| =
          dist (eval x) (eval 1) := by
            rw [Real.dist_eq]
      _ ≤ (K : ℝ) * dist x 1 := hK.dist_le_mul x hx_mem 1 h_one_mem
      _ = (K : ℝ) / ((n : ℝ) + 2) := by
            rw [h_dist_x_one]
            ring
  have h_small : (K : ℝ) / ((n : ℝ) + 2) < 15 / 4 := by
    have h_pos : 0 < (n : ℝ) + 2 := by
      positivity
    rw [div_lt_iff₀ h_pos]
    nlinarith
  linarith

/-- The dyadic oscillation is zero at the origin. -/
public theorem eval_zero :
    eval 0 = 0 := by
  have h_mem : (0 : ℝ) ∈ domain := by
    simp [domain]
  -- At the origin, the defining `if` branches reduce directly to `0`.
  simp [eval, h_mem]

/-- The dyadic oscillation satisfies `eval x = eval (-x)` for `x ∈ [-1, 0)`. -/
public theorem eval_symmOnLeft :
    ∀ x ∈ Set.Ico (-1 : ℝ) 0,
      eval x = eval (-x) := by
  intro x hx
  have hx_mem : x ∈ domain := by
    constructor
    · exact hx.1
    · linarith [hx.2]
  have hnegx_mem : -x ∈ domain := by
    constructor
    · linarith [hx.2]
    · linarith [hx.1]
  have hx_ne : x ≠ 0 := by
    linarith [hx.2]
  -- On `[-1, 0)`, both `x` and `-x` stay inside the domain, so the evenness helper applies.
  simpa using (eval_neg_eq_of_mem_domain hx_mem hnegx_mem hx_ne).symm

end Real.DyadicOscillation
