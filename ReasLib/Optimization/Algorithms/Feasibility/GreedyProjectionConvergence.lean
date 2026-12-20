/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shu Miao, Zhiyan Wang, Suwan Wu, Changyu Zou, Xinyi Guo, Yunxi Duan, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Topology.MetricSpace.ProperSpace
public import ReasLib.Analysis.MetricSpace.Fejer
public import ReasLib.Analysis.Series.SummationByParts
public import ReasLib.Optimization.Algorithms.Feasibility.GreedyProjection

/-!
# Convergence of greedy projections

Projecting onto one member of a finite family of closed convex sets
decreases squared distance to any common feasible point by at least
the squared step length. Thus the iterates are Fejér monotone with
respect to the intersection and have square-summable steps when the
intersection is nonempty.

Selecting a farthest set makes the vanishing step lengths control
the distances to every constraint set. In a proper Hilbert space the
bounded trajectory has a feasible cluster point, and Fejér monotonicity
gives convergence to that point.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapter 8.
-/

@[expose] public section

section
noncomputable section
open Set Filter Topology Metric InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {m : ℕ} {S : Fin m → Set E}
variable {hS : ∀ j, (S j).Nonempty} {hclosed : ∀ j, IsClosed (S j)}
variable {hconvex : ∀ j, Convex ℝ (S j)} {i : ℕ → E → Fin m} {x0 : E}
local notation "x" => greedy_projection_method S hS hclosed hconvex i x0

/- Every projection step has a squared-distance potential decrease, independently
of how its set was selected. The residual is the actual recursive iterate step. -/
theorem greedy_projection_method_step_potential {z : E} (hz : z ∈ ⋂ j, S j) (n : ℕ) :
    ‖x (n+1)-z‖^2+‖x (n+1)-x n‖^2 ≤ ‖x n-z‖^2 := by
  let j := i n (x n)
  let p : E := metricProjection (S j) (hS j) (hclosed j) (hconvex j) (x n)
  have hstep : x (n+1) = p := by rfl
  have hv := inner_sub_metricProjection_le_zero (S j) (hS j) (hclosed j) (hconvex j)
    (x n) z (mem_iInter.mp hz j)
  change inner ℝ (x n-p) (z-p) ≤ 0 at hv
  have hneg : z-p = -(p-z) := by abel
  rw [hneg, inner_neg_right] at hv
  have he : x n-z = (x n-p)+(p-z) := by abel
  have hn := norm_add_sq_real (x n-p) (p-z)
  rw [← he] at hn
  rw [hstep, norm_sub_rev p (x n)]
  nlinarith

/- Fejér monotonicity follows from projection optimality, with no assumed
boundedness or convergence. -/
theorem greedy_projection_method_fejer :
    IsFejerMonotoneWithRespectTo x (⋂ j, S j) := by
  intro z hz n
  have h := greedy_projection_method_step_potential (hS := hS) (hclosed := hclosed) (hconvex := hconvex) hz n (i := i) (x0 := x0)
  have hsq : ‖x (n+1)-z‖^2 ≤ ‖x n-z‖^2 := by nlinarith [sq_nonneg ‖x (n+1)-x n‖]
  simpa only [dist_eq_norm] using (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/- Projection increments have summable squares whenever a common feasible point exists. -/
theorem greedy_projection_method_summable_step_squares (hne : (⋂ j, S j).Nonempty) :
    Summable (fun n => ‖x (n+1)-x n‖^2) := by
  obtain ⟨z, hz⟩ := hne
  apply Real.summable_of_nonneg_of_le_sub (V := fun n => ‖x n-z‖^2) (L := 0)
    (fun _ => sq_nonneg _) (fun _ => sq_nonneg _)
  intro n
  have h := greedy_projection_method_step_potential (hS := hS) (hclosed := hclosed) (hconvex := hconvex) hz n (i := i) (x0 := x0)
  linarith

/- In a proper Hilbert space, the farthest-set selection rule makes the recursive
greedy projection method converge to one common feasible point. Residual decay,
boundedness and a feasible cluster point are proved from the updates. -/
theorem greedy_projection_method_tendsto_feasible [ProperSpace E]
    (hne : (⋂ j, S j).Nonempty)
    (hadm : greedy_projection_method_is_admissible S hS hclosed hconvex i x0) :
    ∃ p, p ∈ ⋂ j, S j ∧ Tendsto x atTop (𝓝 p) := by
  have hf : IsFejerMonotoneWithRespectTo x (⋂ j, S j) := greedy_projection_method_fejer (hS := hS) (hclosed := hclosed) (hconvex := hconvex)
  have hzero : Tendsto (fun n => ‖x (n+1)-x n‖) atTop (𝓝 0) := by
    simpa using (greedy_projection_method_summable_step_squares (hS := hS) (hclosed := hclosed) (hconvex := hconvex) hne
      (i := i) (x0 := x0)).tendsto_atTop_zero.sqrt
  have hd (j : Fin m) : Tendsto (fun n => infDist (x n) (S j)) atTop (𝓝 0) := by
    apply squeeze_zero (fun _ => infDist_nonneg) ?_ hzero
    intro n
    have h := greedy_projection_method_selected_set_farthest hadm n j
    have he := infDist_eq_dist_metricProjection (S (i n (x n))) (hS _) (hclosed _)
      (hconvex _) (x n)
    have he' : infDist (x n) (S (i n (x n))) = ‖x (n+1)-x n‖ := by
      change infDist (x n) (S (i n (x n))) = _
      rw [greedy_projection_method_succ, ← dist_eq_norm']
      exact he
    exact h.trans he'.le
  have hcluster {p : E} (hp : MapClusterPt p atTop x) : p ∈ ⋂ j, S j := by
    obtain ⟨φ, hφ, hpφ⟩ := hp.tendsto_subseq
    apply mem_iInter.mpr
    intro j
    apply ((hclosed j).mem_iff_infDist_zero (hS j)).mpr
    exact tendsto_nhds_unique ((continuous_infDist_pt (S j)).continuousAt.tendsto.comp hpφ)
      ((hd j).comp hφ.tendsto_atTop)
  obtain ⟨z, hz⟩ := hne
  have hanti := (isFejerMonotoneWithRespectTo_iff_antitone_dist x _).mp hf z hz
  obtain ⟨p, _, hp⟩ := (isCompact_closedBall z (dist (x 0) z)).exists_mapClusterPt
    (f := atTop) (u := x) (tendsto_principal.mpr (Eventually.of_forall
      (fun n => mem_closedBall.mpr (hanti (Nat.zero_le n)))))
  obtain ⟨q, hq, hconv⟩ := tendsto_to_limitPoint_of_isFejerMonotoneWithRespectTo
    hf (fun _ h => hcluster h) ⟨p, hp⟩
  exact ⟨q, hcluster hq, hconv⟩
