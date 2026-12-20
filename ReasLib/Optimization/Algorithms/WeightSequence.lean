/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Finset.Range
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Accumulated weights and normalized coefficients

For a real sequence `a`, this module defines the partial sums `Aₖ = ∑ᵢ₌₀ᵏ aᵢ`
and the coefficients `τₖ = aₖ₊₁ / Aₖ₊₁`. For positive weights satisfying
`aₖ₊₁² ≤ Aₖ₊₁`, the coefficient belongs to `[0, 1]` and its square is bounded
by `1 / Aₖ₊₁`.

The schedule `aₖ = (k + 1) / 2` satisfies the square bound and has
`Aₖ = (k + 1) (k + 2) / 4` and `τₖ = 2 / (k + 3)`.

## References

* Yurii Nesterov, *Introductory Lectures on Convex Optimization: A Basic Course*
  (2004), Chapter 6.
* Yurii Nesterov, *Smooth minimization of non-smooth functions*, Section 3.
-/

@[expose] public section

open scoped BigOperators

noncomputable section

/-- The accumulated weights of a real sequence `a`, with
`A_t = ∑_{k=0}^t a_k` at index `t`. -/
def accumulatedWeights (a : ℕ → ℝ) : ℕ → ℝ :=
  fun t ↦ ∑ k ∈ Finset.range (t + 1), a k

/-- The accumulated weight at index `t` is the sum of `a k` from `k = 0` through `t`. -/
theorem accumulatedWeights_apply
    (a : ℕ → ℝ) (t : ℕ) :
    accumulatedWeights a t = ∑ k ∈ Finset.range (t + 1), a k := rfl

/-- The normalized coefficient at index `t` is the next weight `a (t + 1)` divided by
the accumulated weight through index `t + 1`. -/
def weightCoefficient (a : ℕ → ℝ) (t : ℕ) : ℝ :=
  a (t + 1) / accumulatedWeights a (t + 1)

/-- The coefficient at index `t` expands to the ratio of the next weight to the
accumulated weight through index `t + 1`. -/
theorem weightCoefficient_apply
    (a : ℕ → ℝ) (t : ℕ) :
    weightCoefficient a t = a (t + 1) / accumulatedWeights a (t + 1) := rfl

/-- For positive weights whose next square is bounded by the next accumulated weight,
the next accumulated weight is positive, the normalized coefficient lies in `[0, 1]`,
and its square is bounded by the reciprocal of that accumulated weight. -/
lemma weightCoefficient_bounds (α : ℕ → ℝ) (k : ℕ) (hα_pos : ∀ k, 0 < α k)
    (hα_sq : ∀ k, (α (k + 1)) ^ 2 ≤ accumulatedWeights α (k + 1)) :
    let A := accumulatedWeights α (k + 1)
    let τ := weightCoefficient α k
    0 < A ∧ 0 ≤ τ ∧ τ ≤ 1 ∧ τ ^ 2 ≤ 1 / A := by
  classical
  let A := accumulatedWeights α (k + 1)
  let τ := weightCoefficient α k
  have hsum : A = accumulatedWeights α k + α (k + 1) := by
    simp [A, accumulatedWeights, Finset.sum_range_succ, add_comm, add_left_comm, add_assoc]
  have hsum_nonneg : 0 ≤ accumulatedWeights α k := by
    unfold accumulatedWeights
    exact Finset.sum_nonneg (fun i _ => le_of_lt (hα_pos i))
  have hA_ge : α (k + 1) ≤ A := by
    have : α (k + 1) ≤ accumulatedWeights α k + α (k + 1) := by
      nlinarith [hsum_nonneg]
    simpa [hsum] using this
  have hA_pos : 0 < A := lt_of_lt_of_le (hα_pos (k + 1)) hA_ge
  have hτ_nonneg : 0 ≤ τ := by
    exact div_nonneg (le_of_lt (hα_pos (k + 1))) (le_of_lt hA_pos)
  have hτ_le : τ ≤ 1 := by
    have hA_nonneg : 0 ≤ A := le_of_lt hA_pos
    have hτ_le' : α (k + 1) / A ≤ 1 := by
      exact div_le_one_of_le₀ hA_ge hA_nonneg
    simpa [τ, weightCoefficient, A] using hτ_le'
  have hA_ne : A ≠ 0 := ne_of_gt hA_pos
  have hτ_sq : τ ^ 2 ≤ 1 / A := by
    have hA2_pos : 0 < A ^ 2 := by
      exact pow_pos hA_pos 2
    have hineq : (α (k + 1)) ^ 2 ≤ (1 / A) * A ^ 2 := by
      have hcalc : (1 / A) * A ^ 2 = A := by
        field_simp [hA_ne]
      have hα_sq' : (α (k + 1)) ^ 2 ≤ A := by
        simpa [A] using hα_sq k
      calc
        (α (k + 1)) ^ 2 ≤ A := hα_sq'
        _ = (1 / A) * A ^ 2 := by
          symm
          exact hcalc
    have hdiv : (α (k + 1)) ^ 2 / A ^ 2 ≤ 1 / A := by
      exact (div_le_iff₀ hA2_pos).2 hineq
    simpa [τ, weightCoefficient, A, div_pow] using hdiv
  refine ⟨hA_pos, hτ_nonneg, hτ_le, hτ_sq⟩

/-- The accumulated weight through index `k` for weights `(k + 1) / 2` is
`(k + 1) * (k + 2) / 4`. -/
lemma accumulatedWeights_half_succ (k : ℕ) :
    accumulatedWeights (fun k => ((k : ℝ) + 1) / 2) k =
      ((k : ℝ) + 1) * ((k : ℝ) + 2) / 4 := by
  induction k with
  | zero =>
      simp [accumulatedWeights]
      norm_num
  | succ k ih =>
      have hsum :
          accumulatedWeights (fun k => ((k : ℝ) + 1) / 2) (k + 1) =
            accumulatedWeights (fun k => ((k : ℝ) + 1) / 2) k + ((k : ℝ) + 2) / 2 := by
        simp [accumulatedWeights, Finset.sum_range_succ, add_comm, add_left_comm]
        ring
      have hcalc :
          accumulatedWeights (fun k => ((k : ℝ) + 1) / 2) (k + 1) =
            ((k : ℝ) + 1 + 1) * ((k : ℝ) + 1 + 2) / 4 := by
        calc
          accumulatedWeights (fun k => ((k : ℝ) + 1) / 2) (k + 1) =
              accumulatedWeights (fun k => ((k : ℝ) + 1) / 2) k + ((k : ℝ) + 2) / 2 := hsum
          _ =
              ((k : ℝ) + 1) * ((k : ℝ) + 2) / 4 + ((k : ℝ) + 2) / 2 := by
            simp [ih]
          _ = ((k : ℝ) + 2) * ((k : ℝ) + 3) / 4 := by
            have h2 : (2 : ℝ) ≠ 0 := by norm_num
            have h4 : (4 : ℝ) ≠ 0 := by norm_num
            field_simp [h2, h4]
            ring
          _ = ((k : ℝ) + 1 + 1) * ((k : ℝ) + 1 + 2) / 4 := by
            ring
      simpa [add_assoc, add_left_comm, add_comm] using hcalc

/-- For weights `(k + 1) / 2`, the next weight divided by the accumulated weight
through index `k + 1` is `2 / (k + 3)`. -/
lemma weightCoefficient_half_succ (k : ℕ) :
    weightCoefficient (fun k => ((k : ℝ) + 1) / 2) k =
      2 / ((k : ℝ) + 3) := by
  rw [weightCoefficient_apply, accumulatedWeights_half_succ]
  push_cast
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hk2 : (k : ℝ) + 2 ≠ 0 := by linarith
  have hk3 : (k : ℝ) + 3 ≠ 0 := by linarith
  have h2 : (k : ℝ) + 1 + 1 = (k : ℝ) + 2 := by ring
  have h3 : (k : ℝ) + 1 + 2 = (k : ℝ) + 3 := by ring
  rw [h2, h3]
  field_simp [hk2, hk3]
  ring

/-- The initial weight in the schedule `(k + 1) / 2` belongs to `(0, 1]`. -/
lemma half_succ_zero_mem_Ioc :
    (fun k : ℕ => ((k : ℝ) + 1) / 2) 0 ∈ Set.Ioc (0 : ℝ) 1 := by
  simp [Set.mem_Ioc]
  norm_num

/-- The square of each successor weight in the schedule `(k + 1) / 2` is at most
the accumulated weight through that successor index. -/
lemma half_succ_sq_le_accumulatedWeights (k : ℕ) :
    (fun k => ((k : ℝ) + 1) / 2) (k + 1) ^ 2 ≤
      accumulatedWeights (fun k => ((k : ℝ) + 1) / 2) (k + 1) := by
  have hAk :
      accumulatedWeights (fun k => ((k : ℝ) + 1) / 2) (k + 1) =
        ((k : ℝ) + 2) * ((k : ℝ) + 3) / 4 := by
    calc
      accumulatedWeights (fun k => ((k : ℝ) + 1) / 2) (k + 1) =
          ((k : ℝ) + 1 + 1) * ((k : ℝ) + 1 + 2) / 4 := by
        simpa using accumulatedWeights_half_succ (k + 1)
      _ = ((k : ℝ) + 2) * ((k : ℝ) + 3) / 4 := by
        ring
  have hk_nonneg : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Nat.zero_le k)
  have hk2_nonneg : 0 ≤ (k : ℝ) + 2 := by linarith
  have hk2_le : (k : ℝ) + 2 ≤ (k : ℝ) + 3 := by linarith
  have hineq : ((k : ℝ) + 2) ^ 2 ≤ ((k : ℝ) + 2) * ((k : ℝ) + 3) := by
    have h := mul_le_mul_of_nonneg_left hk2_le hk2_nonneg
    simpa [pow_two, mul_comm, mul_left_comm, mul_assoc] using h
  have hquarter : (0 : ℝ) ≤ (4 : ℝ)⁻¹ := by norm_num
  have hineq' :
      ((k : ℝ) + 2) ^ 2 / 4 ≤ ((k : ℝ) + 2) * ((k : ℝ) + 3) / 4 := by
    have h := mul_le_mul_of_nonneg_right hineq hquarter
    simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using h
  calc
    (fun k => ((k : ℝ) + 1) / 2) (k + 1) ^ 2 = (((k : ℝ) + 2) / 2) ^ 2 := by
      have hnum : (k : ℝ) + 1 + 1 = (k : ℝ) + 2 := by
        ring
      simp [hnum]
    _ = ((k : ℝ) + 2) ^ 2 / 4 := by
      have h2 : (2 : ℝ) ≠ 0 := by norm_num
      field_simp [h2]
      ring
    _ ≤ accumulatedWeights (fun k => ((k : ℝ) + 1) / 2) (k + 1) := by
      simpa [hAk] using hineq'

/-- The weights `(k + 1) / 2` have accumulated weights `(k + 1) * (k + 2) / 4`,
normalized coefficients `2 / (k + 3)`, an initial weight in `(0, 1]`, and
squared successor weights bounded by their corresponding accumulated weights. -/
theorem half_succ_weight_schedule :
    let α : ℕ → ℝ := fun k => ((k : ℝ) + 1) / 2
    (∀ k, accumulatedWeights α k = ((k : ℝ) + 1) * ((k : ℝ) + 2) / 4) ∧
    (∀ k, weightCoefficient α k = 2 / ((k : ℝ) + 3)) ∧
    α 0 ∈ Set.Ioc (0 : ℝ) 1 ∧
    (∀ k, (α (k + 1)) ^ 2 ≤ accumulatedWeights α (k + 1)) := by
  refine ⟨accumulatedWeights_half_succ, weightCoefficient_half_succ,
    half_succ_zero_mem_Ioc, ?_⟩
  intro k
  simpa only [Nat.cast_add, Nat.cast_one] using half_succ_sq_le_accumulatedWeights k

end
