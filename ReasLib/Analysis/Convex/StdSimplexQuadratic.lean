/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Convex.StdSimplex
public import Mathlib.Analysis.Convex.Strong
public import ReasLib.Analysis.Convex.ProxRegularizer
public import ReasLib.Analysis.Normed.Lp.PiLp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
public import ReasLib.Analysis.Convex.StandardSimplex

/-!
# The quadratic prox function on the standard simplex

The quadratic prox function is half the sum of squared deviations from
the uniform coordinate `1 / n`. On the simplex the sum of squared deviations
equals the sum of squared coordinates minus `1 / n`. The module proves the
prox-diameter bound `1 - 1 / n` and strong convexity with modulus one in the
coordinate supremum norm.

## References

* Yurii Nesterov, *Lectures on Convex Optimization* (2018), Chapter 6.
-/

public section

open scoped BigOperators

namespace stdSimplex

/-- For a point of the standard simplex, the sum of squared deviations from the uniform
coordinate `1 / n` equals the sum of squared coordinates minus `1 / n`. -/
theorem sum_sq_sub_uniform_eq (n : ℕ) (x : Fin n → ℝ) (hx : x ∈ standardSimplex ℝ (Fin n)) :
    (∑ i, (x i - (1 / (n : ℝ))) ^ (2 : ℕ)) = (∑ i, (x i) ^ (2 : ℕ)) - (1 / (n : ℝ)) := by
  set a : ℝ := 1 / (n : ℝ)
  have hsum : (∑ i, x i) = 1 := hx.2
  have hna : (n : ℝ) * a ^ (2 : ℕ) = a := by
    by_cases hn : n = 0
    · subst n
      simp [a]
    · have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
      unfold a
      field_simp
  calc
    (∑ i, (x i - a) ^ (2 : ℕ)) =
        ∑ i, ((x i) ^ (2 : ℕ) - (2 * a) * x i + a ^ (2 : ℕ)) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    _ = (∑ i, (x i) ^ (2 : ℕ)) - (2 * a) * (∑ i, x i) + (n : ℝ) * a ^ (2 : ℕ) := by
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ = (∑ i, (x i) ^ (2 : ℕ)) - a := by rw [hsum, hna]; ring

/-- The quadratic prox-function given by half the sum of squared deviations from `1 / n`
has prox-diameter bounded by `1 - 1 / n` on the standard simplex. -/
theorem uniformQuadratic_proxDiameterBound (n : ℕ) :
    IsProxDiameterBound (standardSimplex ℝ (Fin n))
      (fun x : Fin n → ℝ => (1 / 2 : ℝ) * ∑ i, (x i - (1 / (n : ℝ))) ^ (2 : ℕ))
      (1 - 1 / (n : ℝ)) := by
  intro x hx
  by_cases hn : n = 0
  · subst n
    have h : (0 : ℝ) = 1 := by simpa using hx.2
    exact (zero_ne_one h).elim
  · have hsq : (∑ i, (x i) ^ (2 : ℕ)) ≤ 1 := by
      rw [← hx.2]
      exact Finset.sum_le_sum fun i _ => by
        have hi := standardSimplex.le_one ⟨x, hx⟩ i
        change x i ≤ 1 at hi
        simpa only [pow_two, mul_one] using
          mul_le_mul_of_nonneg_left hi (hx.1 i)
    have hn_one : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
    have hD : 0 ≤ (1 : ℝ) - 1 / n := by
      rw [one_div]
      exact sub_nonneg.mpr (inv_le_one_of_one_le₀ hn_one)
    dsimp only
    rw [sum_sq_sub_uniform_eq n x hx]
    linarith

/-- The quadratic prox-function given by half the sum of squared deviations from `1 / n`
is `1`-strongly convex on the standard simplex with respect to the coordinate supremum norm. -/
lemma uniformQuadratic_strongConvexOn (n : ℕ) :
    StrongConvexOn (standardSimplex ℝ (Fin n)) 1
      (fun x : Fin n → ℝ => (1 / 2 : ℝ) * ∑ i, (x i - (1 / (n : ℝ))) ^ (2 : ℕ)) := by
  classical
  -- unfold `StrongConvexOn` and provide convexity and the strong convexity inequality
  unfold StrongConvexOn
  refine ⟨?_, ?_⟩
  · exact convex_standardSimplex ℝ (Fin n)
  · intro x hx y hy a b ha hb hab
    set a0 : ℝ := (1 / (n : ℝ))
    set d : (Fin n → ℝ) → ℝ :=
      fun z => (1 / 2 : ℝ) * ∑ i, (z i - a0) ^ (2 : ℕ)
    have hb' : b = 1 - a := by linarith [hab]
    have hsum :
        ∑ i, ((a • x + b • y) i - a0) ^ (2 : ℕ) =
          a * ∑ i, (x i - a0) ^ (2 : ℕ) +
              b * ∑ i, (y i - a0) ^ (2 : ℕ) -
            a * b * ∑ i, (x i - y i) ^ (2 : ℕ) := by
      -- prove the identity coordinatewise and sum it up
      have hcoord :
          ∀ i : Fin n,
            ((a • x + b • y) i - a0) ^ (2 : ℕ) =
              a * (x i - a0) ^ (2 : ℕ) + b * (y i - a0) ^ (2 : ℕ) -
                a * b * (x i - y i) ^ (2 : ℕ) := by
        intro i
        subst hb'
        -- polynomial identity in one dimension, using `a + (1-a) = 1`
        simp [a0, pow_two, smul_eq_mul]
        ring
      have hsum' :
          (∑ i, ((a • x + b • y) i - a0) ^ (2 : ℕ)) =
            ∑ i, (a * (x i - a0) ^ (2 : ℕ) + b * (y i - a0) ^ (2 : ℕ) -
              a * b * (x i - y i) ^ (2 : ℕ)) := by
        refine Finset.sum_congr rfl ?_
        intro i hi
        simpa using hcoord i
      -- now simplify the sum using linearity
      simpa [sub_eq_add_neg, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul, add_assoc,
        add_left_comm, add_comm, mul_assoc, mul_left_comm, mul_comm] using hsum'
    have hnormSq :
        ‖x - y‖ ^ (2 : ℕ) ≤ ∑ i, (x i - y i) ^ (2 : ℕ) := by
      simpa [Pi.sub_apply] using PiLp.norm_sq_le_sum_sq (n := n) (z := x - y)
    have hcoef_nonneg : 0 ≤ a * b * ((1 : ℝ) / 2 * ‖x - y‖ ^ 2) := by
      have : 0 ≤ (1 : ℝ) / 2 * ‖x - y‖ ^ 2 := by positivity
      exact mul_nonneg (mul_nonneg ha hb) this
    -- use the exact quadratic identity and relax `∑ (x-y)^2` to `‖x-y‖^2`
    have hgap :
        a * b * ((1 : ℝ) / 2 * ‖x - y‖ ^ 2) ≤
          a * b * ((1 : ℝ) / 2 * ∑ i, (x i - y i) ^ (2 : ℕ)) := by
      have hcoef : 0 ≤ a * b * ((1 : ℝ) / 2) := by
        exact mul_nonneg (mul_nonneg ha hb) (by norm_num)
      -- rewrite `‖x-y‖^2` as `‖x-y‖^(2:ℕ)` to use `hnormSq`
      have hnormSq' : (‖x - y‖ ^ (2 : ℕ)) ≤ ∑ i, (x i - y i) ^ (2 : ℕ) := hnormSq
      have : ((1 : ℝ) / 2) * ‖x - y‖ ^ (2 : ℕ) ≤ ((1 : ℝ) / 2) * ∑ i, (x i - y i) ^ (2 : ℕ) := by
        exact mul_le_mul_of_nonneg_left hnormSq' (by norm_num)
      -- adjust the exponent `‖x-y‖^2` vs `‖x-y‖^(2:ℕ)`
      have : ((1 : ℝ) / 2 * ‖x - y‖ ^ 2) ≤ ((1 : ℝ) / 2 * ∑ i, (x i - y i) ^ (2 : ℕ)) := by
        simpa [pow_two] using this
      exact mul_le_mul_of_nonneg_left this (mul_nonneg ha hb)
    -- assemble
    have hd_exact :
        d (a • x + b • y) =
          a * d x + b * d y - a * b * ((1 : ℝ) / 2 * ∑ i, (x i - y i) ^ (2 : ℕ)) := by
      -- use `hsum`, then distribute the scalar factors
      set SX : ℝ := ∑ i, (x i - a0) ^ (2 : ℕ)
      set SY : ℝ := ∑ i, (y i - a0) ^ (2 : ℕ)
      set SD : ℝ := ∑ i, (x i - y i) ^ (2 : ℕ)
      have hsumSX :
          ∑ i, ((a • x + b • y) i - a0) ^ (2 : ℕ) = a * SX + b * SY - a * b * SD := by
        simpa [SX, SY, SD] using hsum
      have hsumSX' :
          (∑ i, (a * x i + b * y i - a0) ^ (2 : ℕ)) = a * SX + b * SY - a * b * SD := by
        simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hsumSX
      have hd1 :
          d (a • x + b • y) = (1 / 2 : ℝ) * (a * SX + b * SY - a * b * SD) := by
        simp [d, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hsumSX']
      -- now rewrite `d x` and `d y` and finish by ring
      calc
        d (a • x + b • y) = (1 / 2 : ℝ) * (a * SX + b * SY - a * b * SD) := hd1
        _ = a * ((1 / 2 : ℝ) * SX) + b * ((1 / 2 : ℝ) * SY) - a * b * ((1 / 2 : ℝ) * SD) := by
          ring
        _ = a * d x + b * d y - a * b * ((1 / 2 : ℝ) * SD) := by
          simp [d, SX, SY]
        _ = a * d x + b * d y - a * b * ((1 : ℝ) / 2 * ∑ i, (x i - y i) ^ (2 : ℕ)) := by
          simp [SD, div_eq_mul_inv]
    -- the inequality demanded by `UniformConvexOn`
    -- note `a • d x = a * d x` in `ℝ`
    have :
        d (a • x + b • y) ≤ a * d x + b * d y - a * b * ((1 : ℝ) / 2 * ‖x - y‖ ^ 2) := by
      -- use the exact identity and monotonicity of subtraction
      have :
          a * d x + b * d y - a * b * ((1 : ℝ) / 2 * ∑ i, (x i - y i) ^ (2 : ℕ)) ≤
            a * d x + b * d y - a * b * ((1 : ℝ) / 2 * ‖x - y‖ ^ 2) := by
        -- `X ≤ Y` implies `A - Y ≤ A - X`; use `hgap` in that direction
        have hgap' :
            a * b * ((1 : ℝ) / 2 * ‖x - y‖ ^ 2) ≤
              a * b * ((1 : ℝ) / 2 * ∑ i, (x i - y i) ^ (2 : ℕ)) := by
          -- same as `hgap` but with the `1/2` moved inside
          simpa [mul_assoc, mul_left_comm, mul_comm] using hgap
        exact sub_le_sub_left hgap' (a * d x + b * d y)
      -- conclude
      simpa [hd_exact] using this
    -- rewrite back to the original `let`-function
    simpa [d, a0, d, smul_eq_mul] using this

end stdSimplex
