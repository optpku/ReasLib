/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
-/

module

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Dynamics.Ergodic.Ergodic
public import Mathlib.NumberTheory.Real.Irrational
public import ReasLib.Dynamics.Ergodic.StrongMixing
import Mathlib.Topology.Algebra.Group.SubmonoidClosure
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup
import Mathlib.Topology.MetricSpace.IsometricSMul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import ReasLib.Dynamics.Ergodic.Translation

/-!
# Strong mixing and irrational circle rotations

An irrational rotation of the unit additive circle is ergodic and fails
strong mixing for normalized Haar measure. A quarter-arc around zero has
positive measure, but its intersection with its pullback under the iterated
rotation is empty at arbitrarily large times. The measures of these
intersections therefore cannot converge to the square of the arc's measure.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 20.
-/

public section

open MeasureTheory Filter

/-- Volume on the additive circle of period one has total mass one. -/
instance UnitAddCircle.instIsProbabilityMeasureVolume :
    IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  ⟨UnitAddCircle.measure_univ⟩

namespace AddCircle

/-- The quarter-arc of `UnitAddCircle` centered at `0`. -/
abbrev quarterArc : Set UnitAddCircle :=
  Metric.closedBall (0 : UnitAddCircle) (1 / 8 : ℝ)

/-- The quarter-arc obstruction set is measurable. -/
lemma measurableSet_quarterArc : MeasurableSet quarterArc :=
  measurableSet_closedBall

/-- Every tail of the irrational `ℕ`-orbit hits the open ball around the
antipode `1 / 2`. -/
private lemma exists_ge_nsmul_mem_oppositeBall
    (r : ℝ) (hr : Irrational r) (N : ℕ) :
    ∃ n ≥ N, n • (r : UnitAddCircle) ∈
      Metric.ball ((1 / 2 : ℝ) : UnitAddCircle) (1 / 8 : ℝ) := by
  let a : UnitAddCircle := (r : UnitAddCircle)
  let U : Set UnitAddCircle :=
    (fun t : UnitAddCircle ↦ N • a + t) ⁻¹' Metric.ball ((1 / 2 : ℝ) : UnitAddCircle) (1 / 8 : ℝ)
  have hdense : DenseRange (fun n : ℕ ↦ n • a) := by
    -- Irrationality turns the natural orbit of `a` into a dense subset of the circle.
    apply denseRange_zsmul_iff_nsmul.mp
    exact AddCircle.denseRange_zsmul_coe_iff.mpr (by simpa using hr)
  have hU_open : IsOpen U := by
    -- Translating an open ball preserves openness.
    dsimp [U]
    exact (Metric.isOpen_ball).preimage (continuous_const.add continuous_id)
  have hU_nonempty : U.Nonempty := by
    -- Translating the antipode back gives an explicit point in the preimage.
    refine ⟨((1 / 2 : ℝ) : UnitAddCircle) - N • a, ?_⟩
    change N • a + (((1 / 2 : ℝ) : UnitAddCircle) - N • a) ∈
        Metric.ball ((1 / 2 : ℝ) : UnitAddCircle) (1 / 8 : ℝ)
    rw [add_comm (N • a), sub_add_cancel]
    exact Metric.mem_ball_self (by norm_num)
  obtain ⟨m, hm⟩ := hdense.exists_mem_open hU_open hU_nonempty
  refine ⟨N + m, Nat.le_add_right N m, ?_⟩
  -- Repackage the dense hit as a large orbit time.
  change N • a + m • a ∈ Metric.ball ((1 / 2 : ℝ) : UnitAddCircle) (1 / 8 : ℝ) at hm
  simpa [a, add_nsmul] using hm

/-- Translating the quarter-arc pulls it back to a closed ball centered
at the opposite point. -/
private lemma quarterArc_preimage_add_eq_closedBall
    (t : UnitAddCircle) :
    (fun x : UnitAddCircle ↦ x + t) ⁻¹' quarterArc =
      Metric.closedBall (-t) (1 / 8 : ℝ) := by
  -- Normalize the translation preimage using the closed-ball transport formula.
  change (IsometryEquiv.addRight t) ⁻¹' quarterArc = _
  rw [quarterArc, IsometryEquiv.preimage_closedBall, IsometryEquiv.addRight_symm]
  exact congrArg (fun x : UnitAddCircle ↦ Metric.closedBall x (1 / 8 : ℝ)) (zero_add (-t))

/-- Translation amounts within `1 / 8` of the antipode move the
quarter-arc to a disjoint closed ball. -/
private lemma quarterArc_disjoint_of_mem_oppositeBall
    (t : UnitAddCircle)
    (ht : t ∈ Metric.ball ((1 / 2 : ℝ) : UnitAddCircle) (1 / 8 : ℝ)) :
    Disjoint (Metric.closedBall (0 : UnitAddCircle) (1 / 8 : ℝ))
      (Metric.closedBall (-t) (1 / 8 : ℝ)) := by
  have hhalf : dist (0 : UnitAddCircle) ((1 / 2 : ℝ) : UnitAddCircle) = 1 / 2 := by
    -- The point `1 / 2` is the antipode of `0` on the additive circle.
    simpa [dist_eq_norm] using (AddCircle.norm_half_period_eq (p := (1 : ℝ)))
  have hdist : (1 / 4 : ℝ) < dist (0 : UnitAddCircle) t := by
    -- A point inside the antipodal `1 / 8`-ball stays more than `1 / 4` from `0`.
    have htriangle :
        dist (0 : UnitAddCircle) ((1 / 2 : ℝ) : UnitAddCircle) ≤
          dist (0 : UnitAddCircle) t + dist t ((1 / 2 : ℝ) : UnitAddCircle) :=
      dist_triangle _ _ _
    have hball : dist t ((1 / 2 : ℝ) : UnitAddCircle) < 1 / 8 := ht
    linarith
  have hdist_neg : dist (0 : UnitAddCircle) (-t) = dist (0 : UnitAddCircle) t := by
    -- Negation preserves the distance from `0`.
    simp [dist_eq_norm]
  -- Two closed balls of radius `1 / 8` are disjoint once their centers are more than `1 / 4`
  -- apart.
  refine Metric.closedBall_disjoint_closedBall ?_
  rw [hdist_neg]
  linarith

/-- If the orbit lands near the antipode, then the quarter-arc
self-correlation term vanishes. -/
private lemma iterateSelfCorrelation_eq_zero_of_nsmul_mem_oppositeBall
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
    -- Collapse the iterate of a translation to translation by `n • r`.
    exact add_right_iterate (r : UnitAddCircle) n
  have hdisj :
      Disjoint (Metric.closedBall (0 : UnitAddCircle) (1 / 8 : ℝ))
        (Metric.closedBall (-t) (1 / 8 : ℝ)) :=
    quarterArc_disjoint_of_mem_oppositeBall t (by simpa [t] using hn)
  -- After normalizing the iterate and the preimage, the correlation is the measure of an empty
  -- intersection.
  rw [hIter, quarterArc_preimage_add_eq_closedBall, quarterArc]
  rw [Set.disjoint_iff_inter_eq_empty.mp hdisj, measure_empty]

/-- The quarter-arc self-correlation sequence of an irrational circle
rotation cannot converge to the product limit required by strong mixing. -/
theorem quarterArc_selfCorrelation_not_tendsto
    (r : ℝ) (hr : Irrational r) :
    ¬ Filter.Tendsto
      (fun n : ℕ ↦
        volume
          (quarterArc ∩
            (((fun x : UnitAddCircle ↦ x + (r : UnitAddCircle))^[n]) ⁻¹' quarterArc)))
      Filter.atTop
      (nhds (volume quarterArc * volume quarterArc)) := by
  have hquarterPos : 0 < volume quarterArc := by
    -- A closed ball of positive radius in `UnitAddCircle` has positive measure.
    simpa [quarterArc] using
      (Metric.measure_closedBall_pos (μ := (volume : Measure UnitAddCircle))
        (0 : UnitAddCircle) (show 0 < (1 / 8 : ℝ) by norm_num))
  have hlimitPos : 0 < volume quarterArc * volume quarterArc := by
    -- The limiting product is positive because each marginal measure is positive.
    exact ENNReal.mul_pos hquarterPos.ne' hquarterPos.ne'
  intro htendsto
  have hEventuallyPos :
      ∀ᶠ n in Filter.atTop,
        0 <
          volume
            (quarterArc ∩
              (((fun x : UnitAddCircle ↦ x + (r : UnitAddCircle))^[n]) ⁻¹'
                quarterArc)) := by
    -- Convergence to a positive limit forces eventual positivity of the terms.
    exact htendsto.eventually (Ioi_mem_nhds hlimitPos)
  rcases Filter.eventually_atTop.1 hEventuallyPos with ⟨N, hN⟩
  obtain ⟨n, hnN, hn⟩ := exists_ge_nsmul_mem_oppositeBall r hr N
  have hzero :
      volume
        (quarterArc ∩
          (((fun x : UnitAddCircle ↦ x + (r : UnitAddCircle))^[n]) ⁻¹'
            quarterArc)) = 0 :=
    iterateSelfCorrelation_eq_zero_of_nsmul_mem_oppositeBall r hn
  exact (hN n hnN).ne' hzero

/-- An irrational circle rotation is not strongly mixing. -/
theorem not_stronglyMixing_add_right_of_irrational
    (r : ℝ) (hr : Irrational r) :
    ¬ IsStronglyMixing ((· + (r : UnitAddCircle))) volume := by
  -- Strong mixing would give the product limit for the quarter-arc.
  intro hmix
  exact quarterArc_selfCorrelation_not_tendsto r hr <|
    isStronglyMixing_tendsto_measure_inter_preimage_iterate hmix
      measurableSet_quarterArc measurableSet_quarterArc

/-- Rotation by an irrational real angle on the unit additive circle is ergodic for normalized
Haar measure and fails strong mixing for that same measure. -/
theorem ergodic_and_not_stronglyMixing_add_right_of_irrational
    (r : ℝ) (hr : Irrational r) :
    Ergodic ((· + (r : UnitAddCircle))) AddCircle.haarAddCircle ∧
      ¬ IsStronglyMixing ((· + (r : UnitAddCircle))) AddCircle.haarAddCircle := by
  have hvolume : (volume : Measure UnitAddCircle) = AddCircle.haarAddCircle := by
    simpa only [ENNReal.ofReal_one, one_smul] using
      (AddCircle.volume_eq_smul_haarAddCircle (T := (1 : ℝ)))
  constructor
  · simpa only [hvolume] using (mod_one_rotation_ergodic_iff_irrational r).2 hr
  · simpa only [IsStronglyMixing, hvolume] using not_stronglyMixing_add_right_of_irrational r hr

end AddCircle
