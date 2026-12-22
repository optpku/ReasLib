/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Dynamics.Ergodic.StrongMixing
public import ReasLib.Probability.Entropy.CircleRotation
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.Topology.Instances.AddCircle.DenseSubgroup
import Mathlib.Algebra.Group.Basic
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Topology.Algebra.Group.SubmonoidClosure
import Mathlib.Topology.MetricSpace.IsometricSMul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import all ReasLib.MeasureTheory.Measure.UnitAddCircle

/-!
# Failure of strong mixing for irrational circle rotations

Every tail of the orbit of zero under an irrational rotation meets a
neighborhood of the antipode. At the corresponding times, the closed quarter-arc
about zero is disjoint from its pullback. Its self-correlation therefore vanishes
at arbitrarily large times, ruling out convergence to the strictly positive
square of the arc's measure and hence strong mixing.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 20.
-/

@[expose] public section

open Filter MeasureTheory

noncomputable section

namespace UnitAddCircle

/-- The closed quarter-arc on the unit additive circle is the ball of radius `1 / 8` centered at `0`. -/
abbrev quarterArc : Set UnitAddCircle :=
  Metric.closedBall (0 : UnitAddCircle) (1 / 8 : ℝ)

-- Proof sketch: `quarterArc` is a closed ball in the metric additive circle, hence a
-- Borel set.
/-- The closed quarter-arc centered at zero on the unit additive circle is Borel measurable. -/
theorem measurableSet_quarterArc :
    MeasurableSet quarterArc := by
  simpa [quarterArc] using
    (measurableSet_closedBall :
      MeasurableSet (Metric.closedBall (0 : UnitAddCircle) (1 / 8 : ℝ)))

/-- Right translation by `t` pulls the closed quarter-arc back to the closed ball of
radius `1 / 8` centered at `-t`. -/
private theorem preimage_add_right_quarterArc
    (t : UnitAddCircle) :
    (fun x : UnitAddCircle ↦ x + t) ⁻¹' quarterArc =
      Metric.closedBall (-t) (1 / 8 : ℝ) := by
  -- The quarter-arc is itself a closed ball, so the translation preimage is the translated center.
  have hRadius : 0 ≤ (1 / 8 : ℝ) := by norm_num
  simpa only [quarterArc, Metric.closedEBall_ofReal hRadius, zero_sub] using
    (Metric.preimage_add_right_closedEBall t (0 : UnitAddCircle) (ENNReal.ofReal (1 / 8)))

/-- The quarter-arc self-correlation at time `n` is zero if the translation amount at time `n`
lies in the open ball of radius `1 / 8` about the antipode. -/
private theorem quarterArc_selfCorrelation_eq_zero_of_mem_oppositeBall
    (r : ℝ) {n : ℕ}
    (hn : n • (r : UnitAddCircle) ∈
      Metric.ball ((1 / 2 : ℝ) : UnitAddCircle) (1 / 8 : ℝ)) :
    volume
      (quarterArc ∩
        (((fun x : UnitAddCircle ↦ x + (r : UnitAddCircle))^[n]) ⁻¹' quarterArc)) = 0 := by
  let t : UnitAddCircle := n • (r : UnitAddCircle)
  have hIter :
      ((fun x : UnitAddCircle ↦ x + (r : UnitAddCircle))^[n]) =
        fun x : UnitAddCircle ↦ x + t := by
    -- Collapse the `n`th iterate of a translation to translation by `n • r`.
    exact add_right_iterate (r : UnitAddCircle) n
  have hdisj :
      Disjoint (Metric.closedBall (0 : UnitAddCircle) (1 / 8 : ℝ))
        (Metric.closedBall (-t) (1 / 8 : ℝ)) :=
    quarterArc_disjoint_closedBall_of_mem_oppositeBall t (by simpa [t] using hn)
  -- Rewrite the iterate as a translation by `n • r`, then use the disjointness of the two arcs.
  rw [hIter, preimage_add_right_quarterArc, quarterArc]
  rw [Set.disjoint_iff_inter_eq_empty.mp hdisj, measure_empty]

/-- For an irrational rotation of the unit additive circle, the quarter-arc self-correlation
under standard volume fails to converge to the square of the volume of the arc. -/
-- The orbit of zero visits the open ball of radius `1 / 8` about the antipode at arbitrarily
-- large times. At those times the two arcs are disjoint and the self-correlation is zero.
theorem quarterArc_selfCorrelation_not_tendsto_of_irrational
    (r : ℝ) (hr : Irrational r) :
    ¬ Tendsto
      (fun n : ℕ ↦
        volume
          (quarterArc ∩
            ((fun x : UnitAddCircle ↦ x + (r : UnitAddCircle))^[n]) ⁻¹' quarterArc))
      atTop
      (nhds (volume quarterArc * volume quarterArc)) :=
  by
    have hquarterPos : 0 < volume quarterArc := by
      -- The quarter-arc is a genuine closed ball of positive radius, so it has positive measure.
      simpa [quarterArc] using
        (Metric.measure_closedBall_pos (μ := (volume : Measure UnitAddCircle))
          (0 : UnitAddCircle) (show 0 < (1 / 8 : ℝ) by norm_num))
    have hlimitPos : 0 < volume quarterArc * volume quarterArc := by
      exact ENNReal.mul_pos hquarterPos.ne' hquarterPos.ne'
    intro htendsto
    have hEventuallyPos :
        ∀ᶠ n in atTop,
          0 <
            volume
              (quarterArc ∩
                (((fun x : UnitAddCircle ↦ x + (r : UnitAddCircle))^[n]) ⁻¹'
                  quarterArc)) := by
      -- Convergence to a positive limit forces eventual strict positivity.
      exact htendsto.eventually (Ioi_mem_nhds hlimitPos)
    rcases eventually_atTop.1 hEventuallyPos with ⟨N, hN⟩
    obtain ⟨n, hnN, hn⟩ := exists_ge_nsmul_mem_oppositeBall r hr N
    have hzero :
        volume
          (quarterArc ∩
            (((fun x : UnitAddCircle ↦ x + (r : UnitAddCircle))^[n]) ⁻¹'
              quarterArc)) = 0 :=
      quarterArc_selfCorrelation_eq_zero_of_mem_oppositeBall r hn
    exact (hN n hnN).ne' hzero

end UnitAddCircle
