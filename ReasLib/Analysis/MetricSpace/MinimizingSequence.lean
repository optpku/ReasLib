/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Order.Filter.Extr
public import Mathlib.Topology.MetricSpace.ProperSpace
public import ReasLib.Analysis.MetricSpace.Fejer

/-!
# Convergence of Fejér-monotone minimizing sequences

In a proper metric space, a sequence that is Fejér monotone with respect to
the minimizers of a continuous objective converges to a minimizer if its
objective values tend to the attained minimum. Fejér monotonicity keeps the
sequence in a compact closed ball, and continuity makes every cluster point
a minimizer.
-/

@[expose] public section

section
open Filter Topology Set Metric

/- In a proper metric space, a Fejér-monotone minimizing sequence for a continuous
objective converges to a minimizer. Boundedness and a cluster point are derived
from Fejér monotonicity; neither a candidate limit nor convergence is assumed. -/
theorem exists_isMinOn_tendsto_of_fejer_of_tendsto_value
    {X : Type*} [MetricSpace X] [ProperSpace X] {F : X → ℝ} {x : ℕ → X} {z : X}
    (hF : Continuous F) (hz : IsMinOn F univ z)
    (hvalue : Tendsto (fun n => F (x n)) atTop (𝓝 (F z)))
    (hfejer : IsFejerMonotoneWithRespectTo x {p | IsMinOn F univ p}) :
    ∃ p, IsMinOn F univ p ∧ Tendsto x atTop (𝓝 p) := by
  have hanti := (isFejerMonotoneWithRespectTo_iff_antitone_dist x _).mp hfejer z hz
  have hbounded (n : ℕ) : x n ∈ closedBall z (dist (x 0) z) :=
    mem_closedBall.mpr (hanti (Nat.zero_le n))
  obtain ⟨p, _, hp⟩ := (isCompact_closedBall z (dist (x 0) z)).exists_mapClusterPt (f := atTop) (u := x)
    (tendsto_principal.mpr (Eventually.of_forall hbounded))
  have hcluster {q : X} (hq : MapClusterPt q atTop x) : IsMinOn F univ q := by
    obtain ⟨φ, hφ, hqφ⟩ := hq.tendsto_subseq
    have heq : F q = F z := tendsto_nhds_unique
      (hF.continuousAt.tendsto.comp hqφ) (hvalue.comp hφ.tendsto_atTop)
    intro y hy
    rw [heq]
    exact hz hy
  obtain ⟨q, hq, hconv⟩ := tendsto_to_limitPoint_of_isFejerMonotoneWithRespectTo
    hfejer (fun _ h => hcluster h) ⟨p, hp⟩
  exact ⟨q, hcluster hq, hconv⟩
