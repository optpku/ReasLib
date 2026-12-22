/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Topology.Algebra.Group.SubmonoidClosure
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup

/-! Normalized volume and separation of arcs on the additive circle of period one. -/

public section

open MeasureTheory

/-- The forward orbit of zero under an irrational rotation of the unit additive circle is dense. -/
private theorem UnitAddCircle.denseRange_nsmul_of_irrational
    (r : ℝ) (hr : Irrational r) :
    DenseRange (fun n : ℕ ↦ n • (r : UnitAddCircle)) := by
  -- Convert the standard dense `ℤ`-orbit criterion to the natural-orbit version used below.
  rw [← denseRange_zsmul_iff_nsmul, AddCircle.denseRange_zsmul_coe_iff]
  simpa using hr

/-- Every tail of the forward orbit of zero under an irrational rotation meets the open
ball of radius `1 / 8` centered at the antipode. -/
private theorem UnitAddCircle.exists_ge_nsmul_mem_oppositeBall
    (r : ℝ) (hr : Irrational r) (N : ℕ) :
    ∃ n ≥ N, n • (r : UnitAddCircle) ∈
      Metric.ball ((1 / 2 : ℝ) : UnitAddCircle) (1 / 8 : ℝ) := by
  let a : UnitAddCircle := (r : UnitAddCircle)
  let U : Set UnitAddCircle :=
    (fun t : UnitAddCircle ↦ N • a + t) ⁻¹' Metric.ball ((1 / 2 : ℝ) : UnitAddCircle) (1 / 8 : ℝ)
  have hU_open : IsOpen U := by
    -- Translate the opposite ball by the already-chosen initial orbit segment.
    dsimp [U]
    exact (Metric.isOpen_ball).preimage (continuous_const.add continuous_id)
  have hU_nonempty : U.Nonempty := by
    -- The translated center lands back in the target ball, so the translated ball is nonempty.
    refine ⟨((1 / 2 : ℝ) : UnitAddCircle) - N • a, ?_⟩
    change N • a + (((1 / 2 : ℝ) : UnitAddCircle) - N • a) ∈
        Metric.ball ((1 / 2 : ℝ) : UnitAddCircle) (1 / 8 : ℝ)
    rw [add_comm (N • a), sub_add_cancel]
    exact Metric.mem_ball_self (by norm_num)
  obtain ⟨m, hm⟩ :=
    (UnitAddCircle.denseRange_nsmul_of_irrational r hr).exists_mem_open hU_open hU_nonempty
  refine ⟨N + m, Nat.le_add_right N m, ?_⟩
  -- Repackage the translated hit as a large orbit time.
  change N • a + m • a ∈ Metric.ball ((1 / 2 : ℝ) : UnitAddCircle) (1 / 8 : ℝ) at hm
  simpa [a, add_nsmul] using hm

/-- Volume on the additive circle of period one has total mass one. -/
instance UnitAddCircle.instIsProbabilityMeasureVolume :
    IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  ⟨UnitAddCircle.measure_univ⟩

namespace UnitAddCircle

/-- If `t` lies within distance `1 / 8` of the antipode, the closed balls of radius
`1 / 8` centered at zero and at `-t` are disjoint. -/
private theorem quarterArc_disjoint_closedBall_of_mem_oppositeBall
    (t : UnitAddCircle)
    (ht : t ∈ Metric.ball ((1 / 2 : ℝ) : UnitAddCircle) (1 / 8 : ℝ)) :
    Disjoint (Metric.closedBall (0 : UnitAddCircle) (1 / 8 : ℝ))
      (Metric.closedBall (-t) (1 / 8 : ℝ)) := by
  have hhalf : dist (0 : UnitAddCircle) ((1 / 2 : ℝ) : UnitAddCircle) = 1 / 2 := by
    -- The point `1 / 2` is exactly the antipode of `0` on the unit additive circle.
    simpa [dist_eq_norm] using (AddCircle.norm_half_period_eq (p := (1 : ℝ)))
  have hdist : (1 / 4 : ℝ) < dist (0 : UnitAddCircle) t := by
    -- Anything within `1 / 8` of the antipode stays more than `1 / 4` away from `0`.
    have htriangle :
        dist (0 : UnitAddCircle) ((1 / 2 : ℝ) : UnitAddCircle) ≤
          dist (0 : UnitAddCircle) t + dist t ((1 / 2 : ℝ) : UnitAddCircle) :=
      dist_triangle _ _ _
    have hball : dist t ((1 / 2 : ℝ) : UnitAddCircle) < 1 / 8 := ht
    linarith
  have hdist_neg : dist (0 : UnitAddCircle) (-t) = dist (0 : UnitAddCircle) t := by
    -- Negation preserves the distance from `0` on the additive circle.
    simp [dist_eq_norm]
  -- Two closed balls of radius `1 / 8` cannot meet when their centers are more than `1 / 4` apart.
  refine Metric.closedBall_disjoint_closedBall ?_
  rw [hdist_neg]
  linarith

end UnitAddCircle
