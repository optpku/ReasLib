/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.RegularizedMax
public import ReasLib.Analysis.Convex.EntropyRegularization
import Mathlib.LinearAlgebra.Pi
import Mathlib.Tactic.Ring
public import ReasLib.Analysis.Convex.StandardSimplex

/-!
# Entropy regularization on the simplex

On the standard simplex, its mass-one constraint absorbs the entropy
normalization into a common shift of the dual scores. For positive
temperature `μ`, the resulting regularized maximum is `μ` times the
logarithm of the mean of the exponentiated scores divided by `μ`,
plus the primal linear offset. In dimension zero the simplex
contribution is zero under the real supremum and logarithm conventions.

## References

* Yurii Nesterov, *Smooth Minimization of Non-Smooth Functions* (2005), Section 4.
-/

public section

open scoped BigOperators

namespace ReasLib.Analysis.Convex

/-- On the standard simplex `Δ_m`, rewrite the normalized-entropy maximand as the entropy
objective `∑ u_j s_j - μ ∑ u_j log u_j` with
`s_j = ℓ(e_j) + b_j - μ log m`, absorbing the constant term via `∑ u_j = 1`. -/
theorem simplexEntropyMaximand_eq_coordinateSum (m : ℕ) (μ : ℝ)
    (ℓ : (Fin m → ℝ) →L[ℝ] ℝ) (b : Fin m → ℝ) (u : Fin m → ℝ)
    (hu : u ∈ standardSimplex ℝ (Fin m)) :
    (ℓ u + (∑ j : Fin m, b j * u j) - μ * (Real.log (m : ℝ) + ∑ j : Fin m, u j * Real.log (u j))) =
      (∑ j : Fin m,
          u j *
            (ℓ (fun k : Fin m => if k = j then (1 : ℝ) else 0) + b j - μ * Real.log (m : ℝ))) -
        μ * (∑ j : Fin m, u j * Real.log (u j)) := by
  classical
  have hℓ :
      ℓ u = ∑ j : Fin m, u j * ℓ (fun k : Fin m => if k = j then (1 : ℝ) else 0) := by
    simpa only [smul_eq_mul, eq_comm] using! ℓ.toLinearMap.pi_apply_eq_sum_univ u
  have hu_sum : (∑ j : Fin m, u j) = (1 : ℝ) := hu.2
  have hbu : (∑ j : Fin m, b j * u j) = ∑ j : Fin m, u j * b j := by
    simp [mul_comm]
  have hconst : (∑ j : Fin m, u j * (μ * Real.log (m : ℝ))) = μ * Real.log (m : ℝ) := by
    calc
      (∑ j : Fin m, u j * (μ * Real.log (m : ℝ))) =
          ∑ j : Fin m, (μ * Real.log (m : ℝ)) * u j := by
            simp [mul_comm]
      _ = (μ * Real.log (m : ℝ)) * (∑ j : Fin m, u j) := by
            simp [Finset.mul_sum]
      _ = μ * Real.log (m : ℝ) := by simp [hu_sum]
  have hsum :
      (∑ j : Fin m,
          u j *
            (ℓ (fun k : Fin m => if k = j then (1 : ℝ) else 0) + b j - μ * Real.log (m : ℝ))) =
        (∑ j : Fin m, u j * ℓ (fun k : Fin m => if k = j then (1 : ℝ) else 0)) +
          (∑ j : Fin m, u j * b j) - μ * Real.log (m : ℝ) := by
    calc
      (∑ j : Fin m,
          u j *
            (ℓ (fun k : Fin m => if k = j then (1 : ℝ) else 0) + b j - μ * Real.log (m : ℝ))) =
          ∑ j : Fin m,
            (u j * ℓ (fun k : Fin m => if k = j then (1 : ℝ) else 0) + u j * b j -
              u j * (μ * Real.log (m : ℝ))) := by
            refine Finset.sum_congr rfl ?_
            intro j hj
            ring
      _ =
          (∑ j : Fin m, u j * ℓ (fun k : Fin m => if k = j then (1 : ℝ) else 0)) +
              (∑ j : Fin m, u j * b j) -
            (∑ j : Fin m, u j * (μ * Real.log (m : ℝ))) := by
            simp [Finset.sum_add_distrib, sub_eq_add_neg, add_left_comm, add_comm]
      _ =
          (∑ j : Fin m, u j * ℓ (fun k : Fin m => if k = j then (1 : ℝ) else 0)) +
              (∑ j : Fin m, u j * b j) -
            μ * Real.log (m : ℝ) := by
            simp [hconst]
  -- rewrite the linear terms and expand `-μ * (log m + ...)`
  calc
    (ℓ u + (∑ j : Fin m, b j * u j) - μ * (Real.log (m : ℝ) + ∑ j : Fin m, u j * Real.log (u j))) =
        (∑ j : Fin m, u j * ℓ (fun k : Fin m => if k = j then (1 : ℝ) else 0)) +
          (∑ j : Fin m, u j * b j) - μ * Real.log (m : ℝ) -
            μ * (∑ j : Fin m, u j * Real.log (u j)) := by
          simp [hℓ, hbu, mul_add, sub_eq_add_neg, add_assoc, add_left_comm, add_comm]
    _ =
        (∑ j : Fin m,
            u j *
              (ℓ (fun k : Fin m => if k = j then (1 : ℝ) else 0) + b j - μ * Real.log (m : ℝ))) -
          μ * (∑ j : Fin m, u j * Real.log (u j)) := by
          -- use `hsum` to compress the linear part
          have hsum' :
              (∑ j : Fin m, u j * ℓ (fun k : Fin m => if k = j then (1 : ℝ) else 0)) +
                  (∑ j : Fin m, u j * b j) - μ * Real.log (m : ℝ) =
                ∑ j : Fin m,
                  u j *
                    (ℓ (fun k : Fin m => if k = j then (1 : ℝ) else 0) + b j -
                      μ * Real.log (m : ℝ)) := by
            simpa using hsum.symm
          -- rewrite the linear part using `hsum'`
          simpa using
            congrArg (fun z =>
              z - μ * (∑ j : Fin m, u j * Real.log (u j))) hsum'

/-- The normalized-entropy smoothed primal objective with linear offset `c` and
dual scores `(A x)(e_j) + b_j` is the offset plus the temperature times the log
of the mean of the exponentiated scaled scores. In dimension zero, the empty
simplex contributes zero by the real supremum and logarithm conventions. -/
theorem smoothedPrimalObjective_simplex_eq_logMeanExp (n m : ℕ)
    (A : (Fin n → ℝ) →L[ℝ] ((Fin m → ℝ) →L[ℝ] ℝ)) (c : Fin n → ℝ) (b : Fin m → ℝ) (μ : ℝ)
    (hμ : 0 < μ) :
    let fhat : (Fin n → ℝ) → ℝ := fun x => ∑ i, c i * x i
    let phihat : (Fin m → ℝ) → ℝ := fun u => -∑ j, b j * u j
    let d2 : (Fin m → ℝ) → ℝ :=
      fun u => Real.log (m : ℝ) + ∑ j, u j * Real.log (u j)
    let fbar : (Fin n → ℝ) → ℝ := smoothedPrimalObjective A (standardSimplex ℝ (Fin m)) fhat phihat d2 μ
    fbar =
      fun x =>
        (∑ i, c i * x i) +
          μ * Real.log ((1 / (m : ℝ)) *
            ∑ j,
              Real.exp (((A x) (fun k => if k = j then (1 : ℝ) else 0) + b j) / μ)) := by
  classical
  funext x
  by_cases hm0 : m = 0
  · subst m
    simp [smoothedPrimalObjective_apply, standardSimplex_of_isEmpty_index, Real.sSup_empty]
  · have hm : 0 < m := Nat.pos_of_ne_zero hm0
    let t : Fin m → ℝ := fun j => A x (fun k => if k = j then 1 else 0) + b j
    let s : Fin m → ℝ := fun j => t j - μ * Real.log (m : ℝ)
    rw [smoothedPrimalObjective_apply]
    have himage :
        (smoothedPrimalObjectiveMaximand A (fun u => -∑ j, b j * u j)
          (fun u => Real.log (m : ℝ) + ∑ j, u j * Real.log (u j)) μ x) ''
            standardSimplex ℝ (Fin m) =
        (fun u => (∑ j, u j * s j) - μ * (∑ j, u j * Real.log (u j))) ''
          standardSimplex ℝ (Fin m) := by
      apply Set.image_congr
      intro u hu
      simpa only [smoothedPrimalObjectiveMaximand, sub_neg_eq_add] using!
        simplexEntropyMaximand_eq_coordinateSum m μ (A x) b u hu
    rw [himage, (entropyObjective_softmax_maximizes m μ s hm hμ).2.2]
    rw [show (∑ j, Real.exp (s j / μ)) = (1 / (m : ℝ)) * ∑ j, Real.exp (t j / μ) from
      sum_exp_div_sub_log_card m μ t hm hμ.ne']

end ReasLib.Analysis.Convex
