/-
Copyright (c) 2026 Chenyi Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li
-/
import ReasLib.Optimization.Algorithms.Feasibility.GreedyLinearFeasibility
import Mathlib.Tactic
import Mathlib.Topology.MetricSpace.PiNat

open Matrix Filter Topology
noncomputable section
namespace GreedyLinearFeasibilityCounterexample

private def orbit : ℕ → Fin 2 → ℝ :=
  GreedyLinearFeasibility.iterate (fun _ : Fin 1 => 1) (fun _ => 1) (fun _ _ => 0) 0

private theorem zero_step {k : ℕ} (hk : orbit k = 0) : orbit (k+1) = 1 := by
  change GreedyLinearFeasibility.iterate _ _ _ _ (k+1) = _
  rw [GreedyLinearFeasibility.iterate_succ]
  change (if GreedyLinearFeasibility.normalizedRowResidual (fun _ : Fin 1 => 1)
    (fun _ => 1) (orbit k) 0 > ‖orbit k-(orbit k)⁺‖ then
      orbit k-((dotProduct (1 : Fin 2 → ℝ) (orbit k)-1)/‖(1 : Fin 2 → ℝ)‖^2) • 1
    else (orbit k)⁺) = 1
  rw [hk]
  norm_num [GreedyLinearFeasibility.normalizedRowResidual, dotProduct, Fin.sum_univ_succ]

private theorem one_step {k : ℕ} (hk : orbit k = 1) : orbit (k+1) = 0 := by
  change GreedyLinearFeasibility.iterate _ _ _ _ (k+1) = _
  rw [GreedyLinearFeasibility.iterate_succ]
  change (if GreedyLinearFeasibility.normalizedRowResidual (fun _ : Fin 1 => 1)
    (fun _ => 1) (orbit k) 0 > ‖orbit k-(orbit k)⁺‖ then
      orbit k-((dotProduct (1 : Fin 2 → ℝ) (orbit k)-1)/‖(1 : Fin 2 → ℝ)‖^2) • 1
    else (orbit k)⁺) = 0
  rw [hk]
  norm_num [GreedyLinearFeasibility.normalizedRowResidual, dotProduct, Fin.sum_univ_succ]

private theorem orbit_even_odd (k : ℕ) : orbit (2*k)=0 ∧ orbit (2*k+1)=1 := by
  induction k with
  | zero => exact ⟨rfl, zero_step rfl⟩
  | succ k ih =>
    have h0 : orbit (2*k+2)=0 := by simpa only [Nat.add_assoc] using one_step ih.2
    have h1 := zero_step h0
    simpa only [Nat.mul_succ, Nat.add_assoc] using And.intro h0 h1

/-- The old supremum-norm row formula cycles between `(0,0)` and `(1,1)`.
This is a feasible one-row problem with a valid farthest-row selector. -/
theorem old_sup_norm_formula_has_nonconvergent_feasible_example :
    GreedyLinearFeasibility.IsAdmissible (fun _ : Fin 1 => (1 : Fin 2 → ℝ))
      (fun _ => 1) (fun _ _ => 0) 0 ∧
      (∃ z : Fin 2 → ℝ, (∀ j, 0 ≤ z j) ∧ dotProduct 1 z = 1) ∧
      ¬ ∃ p, Tendsto orbit atTop (𝓝 p) := by
  refine ⟨?_, ?_, ?_⟩
  · intro k
    dsimp only
    intro j
    have hj : j=0 := Fin.eq_zero j
    subst j
    exact le_rfl
  · refine ⟨fun _ => 1/2, fun _ => by norm_num, ?_⟩
    norm_num [dotProduct, Fin.sum_univ_succ]
  · rintro ⟨p, hp⟩
    have hc := (continuous_apply (0 : Fin 2)).continuousAt.tendsto.comp hp
    have h2 : Tendsto (fun n : ℕ => 2*n) atTop atTop :=
      tendsto_atTop_mono (fun n => by omega : ∀ n : ℕ, n ≤ 2*n) tendsto_id
    have h2s : Tendsto (fun n : ℕ => 2*n+1) atTop atTop :=
      (tendsto_add_atTop_nat 1).comp h2
    have hz : p 0 = 0 := tendsto_nhds_unique (hc.comp h2) (by
      simpa only [Function.comp_def, (orbit_even_odd _).1, Pi.zero_apply] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0)))
    have ho : p 0 = 1 := tendsto_nhds_unique (hc.comp h2s) (by
      simpa only [Function.comp_def, (orbit_even_odd _).2, Pi.one_apply] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1)))
    exact zero_ne_one (hz.symm.trans ho)

end GreedyLinearFeasibilityCounterexample
