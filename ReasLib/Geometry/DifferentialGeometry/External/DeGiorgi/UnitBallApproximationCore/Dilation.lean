/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
Upstream project: https://github.com/scottnarmstrong/DeGiorgi
-/

-- Modified 2026-04-28: updated internal import paths for project namespace
import ReasLib.Geometry.DifferentialGeometry.External.DeGiorgi.UnitBallApproximationCore.Rescaling

/-!
# Chapter 02: Unit-Ball Dilation Layer

This module contains the inward and outward dilation machinery around the unit
ball.
-/

noncomputable section

open MeasureTheory Metric Set
open scoped ENNReal

namespace DeGiorgi

variable {d : ℕ} [NeZero d]

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- Pull a witness back from the unit ball by an inverse dilation. -/
noncomputable def MemW1pWitness.dilateToBall
    {p : ℝ≥0∞} {u : E → ℝ} {lam : ℝ} (hlam : 0 < lam)
    (hw : MemW1pWitness p u (Metric.ball (0 : E) 1)) :
    MemW1pWitness p (DeGiorgi.unitBallDilate lam u) (Metric.ball (0 : E) lam) :=
  (hw.compSmul (inv_ne_zero hlam.ne')).restrict Metric.isOpen_ball (by
    have h := Metric.preimage_ball_add_smul (0 : E) (inv_pos.mpr hlam) 1
    simp only [zero_add, div_inv_eq_mul, one_mul] at h
    exact h.ge)


noncomputable def MemW1pWitness.unitBallDilate
    {p : ℝ≥0∞} {u : E → ℝ} {lam : ℝ}
    (hlam : 1 < lam)
    (hw : MemW1pWitness p u (Metric.ball (0 : E) 1)) :
    MemW1pWitness p (unitBallDilate (d := d) lam u) (Metric.ball (0 : E) 1) := by
  exact (hw.dilateToBall (zero_lt_one.trans hlam)).restrict Metric.isOpen_ball
    (Metric.ball_subset_ball hlam.le)

lemma one_lt_midpoint_of_one_lt {lam : ℝ} (hlam : 1 < lam) :
    1 < (1 + lam) / 2 := by
  linarith

lemma midpoint_lt_of_one_lt {lam : ℝ} (hlam : 1 < lam) :
    (1 + lam) / 2 < lam := by
  linarith

omit [NeZero d] in
/-- A cutoff equal to `1` on the unit ball and supported strictly inside `B(0, lam)`. -/
theorem exists_unitBallCutoff_inside {lam : ℝ} (hlam : 1 < lam) :
    ∃ η : Cutoff (0 : E) 1 ((1 + lam) / 2),
      tsupport η.toFun ⊆ Metric.ball (0 : E) lam := by
  obtain ⟨η, _⟩ := Cutoff.exists (d := d) (0 : E)
    (r := 1) (R := (1 + lam) / 2) zero_lt_one (one_lt_midpoint_of_one_lt hlam)
  refine ⟨η, ?_⟩
  exact η.support_subset.trans <| Metric.closedBall_subset_ball (midpoint_lt_of_one_lt hlam)

/-- Outward dilation from the unit ball to the larger ball `B(0, lam)`. -/
noncomputable def MemW1pWitness.unitBallDilateLargeBall
    {p : ℝ} (_hp : 1 ≤ p)
    {u : E → ℝ} {lam : ℝ}
    (hlam : 1 < lam)
    (hw : MemW1pWitness (ENNReal.ofReal p) u (Metric.ball (0 : E) 1)) :
    MemW1pWitness (ENNReal.ofReal p) (DeGiorgi.unitBallDilate (d := d) lam u)
      (Metric.ball (0 : E) lam) :=
  hw.dilateToBall (zero_lt_one.trans hlam)

end DeGiorgi
