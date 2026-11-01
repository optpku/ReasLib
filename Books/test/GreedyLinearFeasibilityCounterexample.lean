import Mathlib.Tactic
import Mathlib.Topology.MetricSpace.PiNat
import ReasLib.MergeRecovery.PrivateAccess
import ReasLib.Optimization.Algorithms.Feasibility.GreedyLinearFeasibility

open Matrix Filter Topology
noncomputable section
namespace GreedyLinearFeasibilityCounterexample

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
