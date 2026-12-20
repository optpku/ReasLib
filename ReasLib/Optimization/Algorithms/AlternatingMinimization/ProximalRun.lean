/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Algorithms.AlternatingMinimization.Proximal
public import ReasLib.Optimization.Problems.TwoBlockObjective
public import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Objective convergence for proximal Gauss–Seidel runs

A two-block run on Euclidean spaces with proper lower semicontinuous
block terms and a continuously differentiable coupling can be described
by successive exact minimizations of quadratically penalized slices.
The objective values are nonincreasing and bounded below by the global
infimum. When this lower bound is finite from below and some iterate
has finite objective value, the values converge to a real limit.
-/

public section

open Filter PALM


namespace AlternatingMinimization

/-- For proper lower semicontinuous Euclidean block terms, a C¹ coupling, and positive
coefficients, a trajectory starting at `p₀` follows the exact proximal Gauss–Seidel scheme
if and only if every step minimizes the two penalized slices in order. Both penalties are
centered at the previous block values, and the second minimization uses the newly chosen
first block. -/
theorem proximal_run_iff {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → WithTop ℝ) (g : EuclideanSpace ℝ (Fin m) → WithTop ℝ)
    (hfProper : WithTop.IsProper f) (hfLsc : LowerSemicontinuous f)
    (hgProper : WithTop.IsProper g) (hgLsc : LowerSemicontinuous g)
    (H : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → ℝ) (hH : ContDiff ℝ 1 H)
    (p₀ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))
    (p : ℕ → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) (hStart : p 0 = p₀)
    (c d : ℕ → ℝ) (hc : ∀ k, 0 < c k) (hd : ∀ k, 0 < d k) :
    let ψ := PALM.objective f g H
    (∀ k, p (k + 1) ∈ AlternatingMinimization.prox_step ψ (c k) (d k) (p k)) ↔
      ∀ k,
        let s := p k
        let t := p (k + 1)
        IsMinOn (fun x ↦ ψ (x, s.2) + WithTop.some ((c k / 2) * ‖x - s.1‖ ^ 2)) Set.univ t.1 ∧
          IsMinOn (fun y ↦ ψ (t.1, y) + WithTop.some ((d k / 2) * ‖y - s.2‖ ^ 2)) Set.univ t.2 := by
  -- Apply the single-sweep equivalence at each index of the given trajectory.
  dsimp only
  exact forall_congr' fun k ↦
    mem_prox_step_iff_of_pos _ (p k) (p (k + 1)) (hc k) (hd k)

/-- Exact proximal Gauss–Seidel sweeps produce a nonincreasing
sequence of objective values. -/
theorem prox_values_antitone {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → WithTop ℝ) (g : EuclideanSpace ℝ (Fin m) → WithTop ℝ)
    (hfProper : WithTop.IsProper f) (hfLsc : LowerSemicontinuous f)
    (hgProper : WithTop.IsProper g) (hgLsc : LowerSemicontinuous g)
    (H : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → ℝ) (hH : ContDiff ℝ 1 H)
    (p : ℕ → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) (c d : ℕ → ℝ)
    (hRun : ∀ k, p (k + 1) ∈ prox_step (objective f g H) (c k) (d k) (p k)) :
    Antitone (objective f g H ∘ p) := by
  -- Discard the nonnegative displacement costs in the sufficient-decrease bound.
  refine antitone_nat_of_succ_le fun k ↦ ?_
  have h := (mem_prox_step_iff _ _ _ _ _).mp (hRun k)
  refine le_trans ?_ (prox_step_sufficient_decrease (hRun k))
  refine le_add_of_nonneg_right ?_
  exact WithTop.coe_nonneg.mpr (add_nonneg (mul_nonneg (half_pos h.1.1).le (sq_nonneg _))
    (mul_nonneg (half_pos h.2.1).le (sq_nonneg _)))

/-- The global infimum of the objective bounds every iterate's
objective value from below, even when the infimum is `⊥`. -/
theorem inf_le_prox_value {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → WithTop ℝ) (g : EuclideanSpace ℝ (Fin m) → WithTop ℝ)
    (hfProper : WithTop.IsProper f) (hfLsc : LowerSemicontinuous f)
    (hgProper : WithTop.IsProper g) (hgLsc : LowerSemicontinuous g)
    (H : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → ℝ) (hH : ContDiff ℝ 1 H)
    (p : ℕ → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) (c d : ℕ → ℝ)
    (hRun : ∀ k, p (k + 1) ∈ prox_step (objective f g H) (c k) (d k) (p k)) (k : ℕ) :
    (⨅ q, (WithBot.some (objective f g H q) : EReal)) ≤
      (WithBot.some (objective f g H (p k)) : EReal) := by
  -- The iterate is one of the points over which the global infimum is taken.
  exact iInf_le _ (p k)

/-- If the objective is bounded below and some iterate has finite
value, the objective values converge to a real limit. -/
theorem prox_values_tendsto {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → WithTop ℝ) (g : EuclideanSpace ℝ (Fin m) → WithTop ℝ)
    (hfProper : WithTop.IsProper f) (hfLsc : LowerSemicontinuous f)
    (hgProper : WithTop.IsProper g) (hgLsc : LowerSemicontinuous g)
    (H : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → ℝ) (hH : ContDiff ℝ 1 H)
    (p : ℕ → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) (c d : ℕ → ℝ)
    (hRun : ∀ k, p (k + 1) ∈ prox_step (objective f g H) (c k) (d k) (p k))
    (hLower : (⊥ : EReal) < (⨅ q, (WithBot.some (objective f g H q) : EReal)))
    (hFinite : ∃ k, objective f g H (p k) < ⊤) :
    let values : ℕ → EReal := WithBot.some ∘ objective f g H ∘ p
    ∃ r : ℝ, Tendsto values atTop (nhds (r : EReal)) := by
  intro values
  -- The decreasing extended-real energy converges to its iterate infimum.
  have hAnti := prox_values_antitone f g hfProper hfLsc hgProper hgLsc H hH p c d hRun
  have hValues : Antitone values := fun _ _ hij ↦ WithBot.coe_le_coe.mpr (hAnti hij)
  have hBot : (⊥ : EReal) < ⨅ k, values k :=
    hLower.trans_le (le_iInf fun k ↦ inf_le_prox_value f g hfProper hfLsc hgProper hgLsc
      H hH p c d hRun k)
  obtain ⟨k, hk⟩ := hFinite
  have hk' : values k < ⊤ := WithBot.coe_lt_coe.mpr hk
  have hTop := (iInf_le values k).trans_lt hk'
  -- A finite iterate and the global lower bound make the limit real.
  refine ⟨(⨅ k, values k).toReal, ?_⟩
  rw [EReal.coe_toReal hTop.ne hBot.ne']
  exact tendsto_atTop_iInf hValues

end AlternatingMinimization
