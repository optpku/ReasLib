/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Subdifferential.Gap
public import ReasLib.Optimization.Algorithms.Subgradient.Normalized
public import Mathlib.Analysis.Convex.Function
import ReasLib.Analysis.Convex.Subdifferential.Optimality
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Relaxed Polyak subgradient runs

At a nonoptimal point the update moves in the normalized negative Riesz
direction by the relaxation parameter times the objective gap divided by
the dual subgradient norm. An iterate that attains the minimum stays fixed.

The squared-distance estimate has a decrease coefficient `λ (2 - λ)`
multiplying the squared gap divided by the squared subgradient norm.
For `0 < λ < 2`, distance to the solution set is nonincreasing.
For positive relaxation, each step length is bounded by `λ` times the
current distance to that set.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*
  (2006), Chapter 14.
-/

@[expose] public section

noncomputable section

open Metric

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- A relaxed Polyak subgradient run starting at `x 1`. Each positive stage selects a
continuous-dual subgradient. At a nonminimizer, the step follows its normalized negative
Riesz direction with stepsize `lam` times the objective gap divided by the subgradient norm.
At a minimizer, the iterate stays fixed. -/
structure IsPolyakSubgradientMethod
    (f : E → ℝ) (x : ℕ → E) (g : ℕ → StrongDual ℝ E) (lam : ℝ) : Prop where
  subgradient_mem (k : ℕ) :
    g (k + 1) ∈ subdifferentialAt f (x (k + 1))
  iterate_succ_of_not_optimal (k : ℕ)
      (hk : x (k + 1) ∉ unconstrained_problem_solutions f) :
      x (k + 2) =
        x (k + 1) +
          (lam * (f (x (k + 1)) - iInf f) / ‖g (k + 1)‖) •
            normalizedSubgradientDirection (g (k + 1))
  iterate_succ_of_optimal (k : ℕ)
      (hk : x (k + 1) ∈ unconstrained_problem_solutions f) :
      x (k + 2) = x (k + 1)

namespace IsPolyakSubgradientMethod

variable {f : E → ℝ} {x : ℕ → E} {g : ℕ → StrongDual ℝ E} {lam : ℝ}

private theorem eq_add_one_of_one_le {k : ℕ} (hk : 1 ≤ k) :
    ∃ m : ℕ, k = m + 1 := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
  exact ⟨m, hm⟩

/-- In a Polyak recursion, a nonoptimal iterate cannot carry the zero subgradient, because
`0 ∈ subdifferentialAt f x` already forces `x ∈ unconstrained_problem_solutions f`. -/
theorem subgradient_ne_zero_of_not_optimal
    (g : ℕ → StrongDual ℝ E) (h_method : IsPolyakSubgradientMethod f x g lam) (k : ℕ)
    (hk : x (k + 1) ∉ unconstrained_problem_solutions f) :
    g (k + 1) ≠ (0 : StrongDual ℝ E) := by
  -- If the chosen subgradient vanished, the zero-subgradient criterion would make the iterate optimal.
  intro hg_zero
  apply hk
  have h_zero_mem : (0 : StrongDual ℝ E) ∈ subdifferentialAt f (x (k + 1)) := by
    simpa [hg_zero] using h_method.subgradient_mem k
  exact mem_unconstrained_problem_solutions_iff.mpr
    (isMinOn_univ_iff_zero_mem_subdifferentialAt.mpr h_zero_mem)

section

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- If the optimal solution set is nonempty, then the Polyak numerator `f(x_(k+1)) - iInf f` is
strictly positive at every nonoptimal iterate. -/
theorem objectiveGap_pos_of_not_optimal
    (h_solution : (unconstrained_problem_solutions f).Nonempty) (k : ℕ)
    (hk : x (k + 1) ∉ unconstrained_problem_solutions f) :
    0 < f (x (k + 1)) - iInf f := by
  have h_lower := iInf_le_of_nonempty_solutions f h_solution (x (k + 1))
  have h_ne : f (x (k + 1)) ≠ iInf f := by
    intro h_eq
    apply hk
    exact (mem_unconstrained_problem_solutions_iff_eq_iInf f h_solution (x (k + 1))).2 h_eq
  exact sub_pos.mpr (lt_of_le_of_ne h_lower (Ne.symm h_ne))

end

/-- The chosen functional at each positive stage of a Polyak run is a subgradient
of the objective at that iterate. -/
theorem polyak_subgradient_mem_at
    (g : ℕ → StrongDual ℝ E)
    (h_method : IsPolyakSubgradientMethod f x g lam) {k : ℕ} (hk : 1 ≤ k) :
    g k ∈ subdifferentialAt f (x k) := by
  -- Reindex the positive stage `k` as `m + 1`.
  obtain ⟨m, rfl⟩ := eq_add_one_of_one_le hk
  simpa using h_method.subgradient_mem m

/-- In a perpetually nonoptimal Polyak run, the chosen subgradient at every positive
stage has strictly positive norm. -/
theorem polyak_subgradient_norm_pos_at
    (g : ℕ → StrongDual ℝ E)
    (h_method : IsPolyakSubgradientMethod f x g lam)
    (h_nonoptimal : ∀ k : ℕ, x (k + 1) ∉ unconstrained_problem_solutions f) {k : ℕ} (hk : 1 ≤ k) :
    0 < ‖g k‖ := by
  -- The nonoptimality hypothesis excludes the zero subgradient after reindexing.
  obtain ⟨m, rfl⟩ := eq_add_one_of_one_le hk
  exact norm_pos_iff.mpr (subgradient_ne_zero_of_not_optimal g h_method m (h_nonoptimal m))

/-- For an attained minimum and positive relaxation, the Polyak stepsize is positive
at every positive stage of a perpetually nonoptimal run. -/
theorem polyak_stepSize_pos_at
    (g : ℕ → StrongDual ℝ E)
    (h_method : IsPolyakSubgradientMethod f x g lam)
    (h_solution : (unconstrained_problem_solutions f).Nonempty)
    (hLam_pos : 0 < lam)
    (h_nonoptimal : ∀ k : ℕ, x (k + 1) ∉ unconstrained_problem_solutions f) {k : ℕ} (hk : 1 ≤ k) :
    0 < lam * (f (x k) - iInf f) / ‖g k‖ := by
  -- Reindex to the stage `m + 1`, then combine positivity of the gap and norm.
  obtain ⟨m, rfl⟩ := eq_add_one_of_one_le hk
  have h_gap :
      0 < f (x (m + 1)) - iInf f :=
    objectiveGap_pos_of_not_optimal h_solution m (h_nonoptimal m)
  have h_norm :
      0 < ‖g (m + 1)‖ :=
    polyak_subgradient_norm_pos_at g h_method h_nonoptimal (show 1 ≤ m + 1 by simp)
  exact div_pos (mul_pos hLam_pos h_gap) h_norm

/-- In a perpetually nonoptimal Polyak run, the successor of each positive stage is
given by the normalized update with the Polyak stepsize. -/
theorem polyak_iterate_succ_at
    (g : ℕ → StrongDual ℝ E)
    (h_method : IsPolyakSubgradientMethod f x g lam)
    (h_nonoptimal : ∀ k : ℕ, x (k + 1) ∉ unconstrained_problem_solutions f) {k : ℕ} (hk : 1 ≤ k) :
    x (k + 1) =
      x k +
        (lam * (f (x k) - iInf f) / ‖g k‖) • normalizedSubgradientDirection (g k) := by
  -- Reindex the positive stage to apply the run update.
  obtain ⟨m, rfl⟩ := eq_add_one_of_one_le hk
  simpa [Nat.add_assoc] using h_method.iterate_succ_of_not_optimal m (h_nonoptimal m)

/-- For an attained minimum, positive relaxation and perpetual nonoptimality, the
Polyak run defines a positive-stepsize subgradient method with the same objective, initial
point, iterates and chosen subgradients, and the exact Polyak stepsize function. -/
def toSubgradientMethod
    (g : ℕ → StrongDual ℝ E)
    (h_method : IsPolyakSubgradientMethod f x g lam)
    (h_solution : (unconstrained_problem_solutions f).Nonempty)
    (hLam_pos : 0 < lam)
    (h_nonoptimal : ∀ k : ℕ, x (k + 1) ∉ unconstrained_problem_solutions f) :
    SubgradientMethod E where
  objective := f
  initialPoint := x 1
  iterate := x
  subgradient := g
  stepSize := (fun k ↦ lam * (f (x k) - iInf f) / (‖g k‖ : ℝ) : ℕ → ℝ)
  iterate_one := rfl
  subgradient_mem := fun _ hk ↦ polyak_subgradient_mem_at g h_method hk
  subgradient_norm_pos := fun _ hk ↦ polyak_subgradient_norm_pos_at g h_method h_nonoptimal hk
  stepSize_pos := fun _ hk ↦ polyak_stepSize_pos_at g h_method h_solution hLam_pos h_nonoptimal hk
  iterate_succ := fun _ hk ↦ polyak_iterate_succ_at g h_method h_nonoptimal hk

end IsPolyakSubgradientMethod

/-- With positive relaxation, a nonoptimal Polyak step satisfies the squared-distance
estimate to any minimizer with decrease term `lam * (2 - lam)` times the squared objective
gap divided by the squared subgradient norm. -/
lemma polyak_sqdist_step_le
    (f : E → ℝ) (x : ℕ → E) (g : ℕ → StrongDual ℝ E) (lam : ℝ)
    (h_solution : (unconstrained_problem_solutions f).Nonempty)
    (hLam_pos : 0 < lam)
    (h_method : IsPolyakSubgradientMethod f x g lam)
    {y : E} (hy : y ∈ unconstrained_problem_solutions f) (k : ℕ)
    (hk : x (k + 1) ∉ unconstrained_problem_solutions f) :
    ‖x (k + 2) - y‖ ^ 2 ≤
      ‖x (k + 1) - y‖ ^ 2 -
        lam * (2 - lam) * (f (x (k + 1)) - iInf f) ^ 2 / ‖g (k + 1)‖ ^ 2 := by
  let gap : ℝ := f (x (k + 1)) - iInf f
  let α : ℝ := lam * gap / ‖g (k + 1)‖
  have hg_ne : g (k + 1) ≠ (0 : StrongDual ℝ E) :=
    IsPolyakSubgradientMethod.subgradient_ne_zero_of_not_optimal g h_method k hk
  have hg_norm_pos : 0 < ‖g (k + 1)‖ := norm_pos_iff.mpr hg_ne
  have hg_norm_ne : ‖g (k + 1)‖ ≠ 0 := ne_of_gt hg_norm_pos
  have hgap_nonneg : 0 ≤ gap := by
    dsimp [gap]
    exact sub_nonneg.mpr (iInf_le_of_nonempty_solutions f h_solution (x (k + 1)))
  have hα_nonneg : 0 ≤ α := by
    dsimp [α]
    exact div_nonneg (mul_nonneg hLam_pos.le hgap_nonneg) (norm_nonneg _)
  have hy_eq : f y = iInf f :=
    (mem_unconstrained_problem_solutions_iff_eq_iInf f h_solution y).1 hy
  have h_subgrad :
      f y ≥ f (x (k + 1)) + g (k + 1) (y - x (k + 1)) :=
    (mem_subdifferentialAt_iff f (x (k + 1)) (g (k + 1))).1 (h_method.subgradient_mem k) y
  have h_eval :
      g (k + 1) (y - x (k + 1)) ≤ -gap := by
    dsimp [gap] at *
    rw [hy_eq] at h_subgrad
    linarith
  have hcoeff_nonneg : 0 ≤ 2 * α / ‖g (k + 1)‖ := by
    exact div_nonneg (mul_nonneg (by positivity) hα_nonneg) (norm_nonneg _)
  have hterm_le :
      (2 * α / ‖g (k + 1)‖) * g (k + 1) (y - x (k + 1)) + α ^ 2 ≤
        -lam * (2 - lam) * gap ^ 2 / ‖g (k + 1)‖ ^ 2 := by
    have hmul :
        (2 * α / ‖g (k + 1)‖) * g (k + 1) (y - x (k + 1)) ≤
          (2 * α / ‖g (k + 1)‖) * (-gap) := by
      exact mul_le_mul_of_nonneg_left h_eval hcoeff_nonneg
    have hcalc :
        (2 * α / ‖g (k + 1)‖) * (-gap) + α ^ 2 =
          -lam * (2 - lam) * gap ^ 2 / ‖g (k + 1)‖ ^ 2 := by
      dsimp [α]
      field_simp [hg_norm_ne]
      ring
    calc
      (2 * α / ‖g (k + 1)‖) * g (k + 1) (y - x (k + 1)) + α ^ 2
          ≤ (2 * α / ‖g (k + 1)‖) * (-gap) + α ^ 2 := by
            simpa [add_comm, add_left_comm, add_assoc] using add_le_add_right hmul (α ^ 2)
      _ = -lam * (2 - lam) * gap ^ 2 / ‖g (k + 1)‖ ^ 2 := hcalc
  -- Rewrite the Polyak update and insert the subgradient inequality at the minimizer `y`.
  rw [h_method.iterate_succ_of_not_optimal k hk]
  rw [norm_sq_normalized_subgradient_step hg_norm_pos α]
  calc
    ‖x (k + 1) - y‖ ^ 2 +
        (2 * α / ‖g (k + 1)‖) * g (k + 1) (y - x (k + 1)) + α ^ 2
        ≤ ‖x (k + 1) - y‖ ^ 2 +
            (-lam * (2 - lam) * gap ^ 2 / ‖g (k + 1)‖ ^ 2) := by
              simpa [add_assoc, add_left_comm, add_comm] using
                add_le_add_left hterm_le (‖x (k + 1) - y‖ ^ 2)
    _ = ‖x (k + 1) - y‖ ^ 2 -
          lam * (2 - lam) * gap ^ 2 / ‖g (k + 1)‖ ^ 2 := by ring

/-- For a convex objective with an attained minimum and relaxation in `(0, 2)`, the
distance from the Polyak iterates to the minimizer set is nonincreasing. -/
lemma polyak_infDist_nonincreasing
    (f : E → ℝ) (x : ℕ → E) (g : ℕ → StrongDual ℝ E) (lam : ℝ)
    (h_convex : ConvexOn ℝ Set.univ f)
    (h_solution : (unconstrained_problem_solutions f).Nonempty)
    (hLam_pos : 0 < lam)
    (hLam_lt_two : lam < 2)
    (h_method : IsPolyakSubgradientMethod f x g lam) :
    ∀ k : ℕ, infDist (x (k + 2)) (unconstrained_problem_solutions f) ≤ infDist (x (k + 1)) (unconstrained_problem_solutions f) := by
  intro k
  by_cases hk : x (k + 1) ∈ unconstrained_problem_solutions f
  case pos =>
    -- At an optimal iterate the Polyak recursion stays fixed.
    simpa [h_method.iterate_succ_of_optimal k hk, infDist_zero_of_mem hk]
  case neg =>
    let _ := h_convex
    -- Compare with a minimizer whose distance is within ε of the infimum.
    refine le_of_forall_pos_lt_add' ?_
    intro ε hε
    have hlt :
        infDist (x (k + 1)) (unconstrained_problem_solutions f) < infDist (x (k + 1)) (unconstrained_problem_solutions f) + ε :=
      lt_add_of_pos_right _ hε
    rcases (Metric.infDist_lt_iff h_solution).1 hlt with ⟨y, hy, hy_dist⟩
    have hsq :=
      polyak_sqdist_step_le f x g lam h_solution hLam_pos h_method hy k hk
    have hdecr_nonneg :
        0 ≤ lam * (2 - lam) * (f (x (k + 1)) - iInf f) ^ 2 / ‖g (k + 1)‖ ^ 2 := by
      have h_two_sub_nonneg : 0 ≤ 2 - lam := sub_nonneg.mpr hLam_lt_two.le
      positivity
    have hsq_drop :
        ‖x (k + 2) - y‖ ^ 2 ≤ ‖x (k + 1) - y‖ ^ 2 := by
      calc
        ‖x (k + 2) - y‖ ^ 2
            ≤ ‖x (k + 1) - y‖ ^ 2 -
                lam * (2 - lam) * (f (x (k + 1)) - iInf f) ^ 2 / ‖g (k + 1)‖ ^ 2 := hsq
        _ ≤ ‖x (k + 1) - y‖ ^ 2 := by nlinarith
    have hnorm :
        ‖x (k + 2) - y‖ ≤ ‖x (k + 1) - y‖ :=
      (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hsq_drop
    calc
      infDist (x (k + 2)) (unconstrained_problem_solutions f) ≤ dist (x (k + 2)) y := Metric.infDist_le_dist_of_mem hy
      _ = ‖x (k + 2) - y‖ := by rw [dist_eq_norm]
      _ ≤ ‖x (k + 1) - y‖ := hnorm
      _ = dist (x (k + 1)) y := by rw [dist_eq_norm]
      _ < infDist (x (k + 1)) (unconstrained_problem_solutions f) + ε := hy_dist

/-- For a convex objective with an attained minimum and relaxation in `(0, 2)`, every
Polyak iterate is at most as far from the minimizer set as the initial iterate. -/
lemma polyak_infDist_le_initial
    (f : E → ℝ) (x : ℕ → E) (g : ℕ → StrongDual ℝ E) (lam : ℝ)
    (h_convex : ConvexOn ℝ Set.univ f)
    (h_solution : (unconstrained_problem_solutions f).Nonempty)
    (hLam_pos : 0 < lam)
    (hLam_lt_two : lam < 2)
    (h_method : IsPolyakSubgradientMethod f x g lam) :
    ∀ k : ℕ, infDist (x (k + 1)) (unconstrained_problem_solutions f) ≤ infDist (x 1) (unconstrained_problem_solutions f) := by
  intro k
  induction k with
  | zero =>
      -- The invariant is exact at the initial iterate.
      simpa
  | succ k ih =>
      -- One Fejer-monotone step keeps the iterate inside the same distance region.
      exact le_trans
        (polyak_infDist_nonincreasing f x g lam h_convex h_solution hLam_pos hLam_lt_two
          h_method k)
        ih

/-- For a convex objective with an attained minimum and positive relaxation, each
Polyak step has length at most `lam` times the current distance to the minimizer set. -/
lemma polyak_step_norm_le_infDist
    (f : E → ℝ) (x : ℕ → E) (g : ℕ → StrongDual ℝ E) (lam : ℝ)
    (h_convex : ConvexOn ℝ Set.univ f)
    (h_solution : (unconstrained_problem_solutions f).Nonempty)
    (hLam_pos : 0 < lam)
    (h_method : IsPolyakSubgradientMethod f x g lam) :
    ∀ k : ℕ,
      ‖x (k + 2) - x (k + 1)‖ ≤ lam * infDist (x (k + 1)) (unconstrained_problem_solutions f) := by
  intro k
  by_cases hk : x (k + 1) ∈ unconstrained_problem_solutions f
  · -- At an optimal iterate, the run stays fixed and the distance is zero.
    rw [h_method.iterate_succ_of_optimal k hk, sub_self, norm_zero]
    rw [infDist_zero_of_mem hk, mul_zero]
  · -- Bound the displacement using the objective gap estimate to the minimizer set.
    let _ := h_convex
    have hg_ne :
        g (k + 1) ≠ (0 : StrongDual ℝ E) :=
      IsPolyakSubgradientMethod.subgradient_ne_zero_of_not_optimal g h_method k hk
    have hg_norm_pos : 0 < ‖g (k + 1)‖ := norm_pos_iff.mpr hg_ne
    let gap : ℝ := f (x (k + 1)) - iInf f
    have hgap_nonneg : 0 ≤ gap := by
      dsimp [gap]
      exact sub_nonneg.mpr (iInf_le_of_nonempty_solutions f h_solution (x (k + 1)))
    have hstep_nonneg : 0 ≤ lam * gap / ‖g (k + 1)‖ := by
      dsimp [gap]
      exact div_nonneg (mul_nonneg hLam_pos.le (sub_nonneg.mpr
        (iInf_le_of_nonempty_solutions f h_solution (x (k + 1))))) (norm_nonneg _)
    have hgap_le :
        gap ≤ ‖g (k + 1)‖ * infDist (x (k + 1)) (unconstrained_problem_solutions f) := by
      -- Apply the gap estimate to the chosen subgradient.
      dsimp [gap]
      simpa using
        objectiveGap_le_subgradientNorm_mul_infDist f h_solution (h_method.subgradient_mem k)
    rw [h_method.iterate_succ_of_not_optimal k hk]
    calc
      ‖x (k + 1) +
          (lam * gap / ‖g (k + 1)‖) • normalizedSubgradientDirection (g (k + 1)) -
          x (k + 1)‖
          = ‖(lam * gap / ‖g (k + 1)‖) • normalizedSubgradientDirection (g (k + 1))‖ := by
              simp
      _ = ‖lam * gap / ‖g (k + 1)‖‖ * ‖normalizedSubgradientDirection (g (k + 1))‖ := by
            rw [norm_smul]
      _ = lam * gap / ‖g (k + 1)‖ := by
            rw [normalizedSubgradientDirection_norm_of_norm_pos _ hg_norm_pos]
            rw [Real.norm_of_nonneg hstep_nonneg]
            ring
      _ ≤ lam * infDist (x (k + 1)) (unconstrained_problem_solutions f) := by
            have hmul :
                lam * gap ≤ lam * (‖g (k + 1)‖ * infDist (x (k + 1)) (unconstrained_problem_solutions f)) := by
              nlinarith [hgap_le, hLam_pos]
            exact (div_le_iff₀ hg_norm_pos).2 (by
              simpa [mul_assoc, mul_left_comm, mul_comm] using hmul)
