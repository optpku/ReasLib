/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@4885723414c12d37f87f501b8d8b3115b62742f8:README.md (formalization Contributors column).
-/

module

public import Mathlib.Analysis.Normed.Module.Basic
public import ReasLib.Analysis.Convex.RelativeInterior
import Mathlib.Analysis.Convex.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Local determination of displacement cones

If two convex sets agree on a ball of positive radius about a common point, their
displacements from that point generate the same cone. Convexity lets each
displacement be shortened along its ray until its endpoint lies in the common
part of the ball.

## References

* Heinz H. Bauschke and Patrick L. Combettes, *Convex Analysis and Monotone
  Operator Theory in Hilbert Spaces* (2nd ed., 2017), Chapter 17.
-/

open scoped Pointwise

private theorem mem_iff_of_inter_ball_eq {E : Type*} [PseudoMetricSpace E]
    {C D : Set E} {x z : E} {ε : ℝ}
    (hEq : C ∩ Metric.ball x ε = D ∩ Metric.ball x ε)
    (hz : z ∈ Metric.ball x ε) :
    z ∈ C ↔ z ∈ D := by
  constructor
  · intro hzC
    have hzCD : z ∈ C ∩ Metric.ball x ε := ⟨hzC, hz⟩
    rw [hEq] at hzCD
    exact hzCD.1
  · intro hzD
    have hzDC : z ∈ D ∩ Metric.ball x ε := ⟨hzD, hz⟩
    rw [← hEq] at hzDC
    exact hzDC.1

private theorem center_add_scale_sub_mem_of_convex {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {C : Set E} {x y : E} {ε : ℝ}
    (hC_convex : Convex ℝ C) (hx : x ∈ C) (hy : y ∈ C) (hε : 0 < ε) :
    x + (ε / (ε + ‖y - x‖)) • (y - x) ∈ C := by
  let t : ℝ := ε / (ε + ‖y - x‖)
  have ht_le_one : t ≤ 1 := by
    dsimp [t]
    rw [div_le_iff₀]
    · nlinarith [hε, norm_nonneg (y - x)]
    · positivity
  have ht_nonneg : 0 ≤ t := by positivity
  have h_one_sub_nonneg : 0 ≤ 1 - t := sub_nonneg.mpr ht_le_one
  have hsum : (1 - t) + t = 1 := by ring
  have hcombo : (1 - t) • x + t • y ∈ C :=
    hC_convex hx hy h_one_sub_nonneg ht_nonneg hsum
  have hxyt : x + t • (y - x) = (1 - t) • x + t • y := by
    rw [smul_sub, sub_eq_add_neg]
    calc
      x + (t • y + -(t • x)) = x + -(t • x) + t • y := by
        abel_nf
      _ = (1 - t) • x + t • y := by
        rw [sub_smul, one_smul, sub_eq_add_neg]
  rw [hxyt]
  exact hcombo

private theorem center_add_scale_sub_mem_ball {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {x y : E} {ε : ℝ} (hε : 0 < ε) :
    x + (ε / (ε + ‖y - x‖)) • (y - x) ∈ Metric.ball x ε := by
  let t : ℝ := ε / (ε + ‖y - x‖)
  have htnorm_lt : t * ‖y - x‖ < ε := by
    have hdiv_lt : ε * ‖y - x‖ / (ε + ‖y - x‖) < ε := by
      rw [div_lt_iff₀]
      · nlinarith [hε, norm_nonneg (y - x)]
      · positivity
    simpa [t, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hdiv_lt
  have ht_nonneg : 0 ≤ t := by positivity
  have hz_sub : x + t • (y - x) - x = t • (y - x) := by
    rw [smul_sub, sub_eq_add_neg]
    abel_nf
  have hnorm_lt : ‖x + t • (y - x) - x‖ < ε := by
    simpa [hz_sub, norm_smul, Real.norm_of_nonneg ht_nonneg] using htnorm_lt
  simpa [Metric.mem_ball, dist_eq_norm] using hnorm_lt

namespace Convex

/-- If two convex sets agree on an open ball of positive radius centered at a common point
`x`, then their displacements from `x` generate the same convex cone. -/
public theorem cone_sub_singleton_eq_of_inter_ball_eq {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {C D : Set E} {x : E}
    (hC : Convex ℝ C) (hD : Convex ℝ D) (hx : x ∈ C ∩ D)
    (hlocal : ∃ ε : ℝ, 0 < ε ∧ C ∩ Metric.ball x ε = D ∩ Metric.ball x ε) :
    Set.cone (C - ({x} : Set E)) = Set.cone (D - ({x} : Set E)) := by
  obtain ⟨ε, hε, hEq⟩ := hlocal
  have inclusion {A B : Set E} (hA : Convex ℝ A) (hB : Convex ℝ B)
      (hxA : x ∈ A) (hAB : A ∩ Metric.ball x ε = B ∩ Metric.ball x ε) :
      Set.cone (A - ({x} : Set E)) ⊆ Set.cone (B - ({x} : Set E)) := by
    intro v hv
    obtain ⟨a, ha, hv⟩ :=
      (mem_cone_iff_exists_pos_smul_mem (hA.sub (convex_singleton x))).mp hv
    obtain ⟨w, hw, rfl⟩ := Set.mem_smul_set.mp hv
    obtain ⟨y, hy, x', hx', rfl⟩ := Set.mem_sub.mp hw
    have hx'x : x' = x := Set.mem_singleton_iff.mp hx'
    subst x'
    let t : ℝ := ε / (ε + ‖y - x‖)
    let z : E := x + t • (y - x)
    have ht_pos : 0 < t := by
      dsimp [t]
      positivity
    have hzA : z ∈ A := center_add_scale_sub_mem_of_convex hA hxA hy hε
    have hzBall : z ∈ Metric.ball x ε := center_add_scale_sub_mem_ball hε
    have hzB : z ∈ B := (mem_iff_of_inter_ball_eq hAB hzBall).mp hzA
    refine (mem_cone_iff_exists_pos_smul_mem (hB.sub (convex_singleton x))).mpr
      ⟨a / t, div_pos ha ht_pos, Set.mem_smul_set.mpr
        ⟨z - x, Set.sub_mem_sub hzB (Set.mem_singleton x), ?_⟩⟩
    have hz_sub : z - x = t • (y - x) := add_sub_cancel_left x _
    rw [hz_sub, smul_smul, div_mul_cancel₀ a ht_pos.ne']
  exact Set.Subset.antisymm (inclusion hC hD hx.1 hEq) (inclusion hD hC hx.2 hEq.symm)

end Convex
