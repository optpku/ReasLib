/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
Upstream project: https://github.com/scottnarmstrong/DeGiorgi
-/

-- Modified 2026-04-28: updated internal import paths for project namespace
-- Modified 2026-05-16: style-warning cleanup
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import ReasLib.Geometry.DifferentialGeometry.External.DeGiorgi.UnitBallApproximationCore.Profiles
import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.Euclidean.WeakDerivative.Dilation

/-!
# Chapter 02: Unit-Ball Rescaling Layer

This module packages the rescaling of Sobolev witnesses to the unit ball.
-/

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace DeGiorgi

variable {d : ℕ} [NeZero d]

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- The dilation used in the star-shaped approximation argument. -/
def unitBallDilate (lam : ℝ) (u : E → ℝ) : E → ℝ :=
  fun x => u (lam⁻¹ • x)


omit [NeZero d] in
lemma unitBallDilate_apply (lam : ℝ) (u : E → ℝ) (x : E) :
    unitBallDilate (d := d) lam u x = u (lam⁻¹ • x) := rfl

omit [NeZero d] in
lemma smul_inv_mem_unitBall {lam : ℝ} (hlam : 1 < lam) {x : E}
    (hx : x ∈ Metric.ball (0 : E) 1) :
    lam⁻¹ • x ∈ Metric.ball (0 : E) 1 := by
  rw [Metric.mem_ball, dist_zero_right] at hx ⊢
  have hlam_pos : 0 < lam := lt_trans zero_lt_one hlam
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hlam_pos.le)]
  have hinv_lt_one : lam⁻¹ < 1 := by
    exact inv_lt_one_of_one_lt₀ hlam
  have hmul : lam⁻¹ * ‖x‖ ≤ ‖x‖ := by
    exact mul_le_of_le_one_left (norm_nonneg x) hinv_lt_one.le
  exact lt_of_le_of_lt hmul hx

/-- Rescaling a witness on `B_R(x₀)` to a witness on the unit ball. -/
noncomputable def MemW1pWitness.rescaleToUnitBall
    {p : ℝ≥0∞} {x₀ : E} {R : ℝ} {u : E → ℝ}
    (hR : 0 < R)
    (hw : MemW1pWitness p u (Metric.ball x₀ R)) :
    MemW1pWitness p (fun z => u (x₀ + R • z)) (Metric.ball (0 : E) 1) :=
  (hw.compAddSmul x₀ hR.ne').restrict Metric.isOpen_ball (by
    rw [Metric.preimage_ball_add_smul _ hR, div_self hR.ne'])

omit [NeZero d] in
@[simp] theorem MemW1pWitness.rescaleToUnitBall_weakGrad
    {p : ℝ≥0∞} {x₀ : E} {R : ℝ} {u : E → ℝ} (hR : 0 < R)
    (hw : MemW1pWitness p u (Metric.ball x₀ R)) :
    (hw.rescaleToUnitBall hR).weakGrad = fun z => R • hw.weakGrad (x₀ + R • z) := rfl

omit [NeZero d] in
@[deprecated_arg hp' _hp' (since := "2026-12-15")]
theorem eLpNorm_rescale_to_unitBall
    {p : ℝ≥0∞} {x₀ : E} {R : ℝ} {f : E → ℝ}
    (hR : 0 < R) (_hp : p ≠ 0) (_hp' : p ≠ ⊤) :
    eLpNorm (fun z => f (x₀ + R • z)) p (volume.restrict (Metric.ball (0 : E) 1)) =
      ENNReal.ofReal (R⁻¹ ^ (d / p.toReal)) *
        eLpNorm f p (volume.restrict (Metric.ball x₀ R)) := by
  have he := Measure.eLpNorm_comp_add_smul volume p x₀ hR.ne' (Metric.ball x₀ R) f
  rw [Metric.preimage_ball_add_smul _ hR, div_self hR.ne'] at he
  rw [he, abs_inv]
  congr 1
  have hfin : Module.finrank ℝ E = d := by simp
  rw [hfin]
  have hRd_pos : (0 : ℝ) < R ^ d := pow_pos hR d
  rw [abs_of_pos hRd_pos]
  rw [show (R ^ d)⁻¹ = R⁻¹ ^ d from (inv_pow R d).symm]
  have hRinv_nonneg : (0 : ℝ) ≤ R⁻¹ := inv_nonneg.mpr hR.le
  rw [ENNReal.ofReal_rpow_of_nonneg (pow_nonneg hRinv_nonneg d) ENNReal.toReal_nonneg]
  congr 1
  rw [← Real.rpow_natCast (R⁻¹) d, ← Real.rpow_mul hRinv_nonneg]
  congr 1
  rw [ENNReal.toReal_div, ENNReal.toReal_one]
  ring

omit [NeZero d] in
/-- Exact scaling for the real Lᵖ seminorm of the gradient, also for p = ∞. -/
theorem MemW1pWitness.lpNorm_weakGrad_rescaleToUnitBall
    {p : ℝ≥0∞} {x₀ : E} {R : ℝ} {u : E → ℝ} (hR : 0 < R)
    (hw : MemW1pWitness p u (Metric.ball x₀ R)) :
    lpNorm (fun z => ‖(hw.rescaleToUnitBall hR).weakGrad z‖) p
        (volume.restrict (Metric.ball (0 : E) 1)) =
      R ^ (1 - (d : ℝ) / p.toReal) *
        lpNorm (fun x => ‖hw.weakGrad x‖) p (volume.restrict (Metric.ball x₀ R)) := by
  have he := Measure.eLpNorm_comp_add_smul volume p x₀ hR.ne' (Metric.ball x₀ R)
    (fun x => ‖hw.weakGrad x‖)
  rw [Metric.preimage_ball_add_smul _ hR, div_self hR.ne', finrank_euclideanSpace_fin] at he
  simp only [rescaleToUnitBall_weakGrad, norm_smul, Real.norm_of_nonneg hR.le]
  change lpNorm (R • (fun z => ‖hw.weakGrad (x₀ + R • z)‖)) p _ = _
  rw [lpNorm_const_smul, ← toReal_eLpNorm, he, ENNReal.toReal_mul, ← ENNReal.toReal_rpow,
    ENNReal.toReal_ofReal (abs_nonneg _), abs_of_pos (by positivity : 0 < (R ^ d)⁻¹),
    toReal_eLpNorm, coe_nnnorm, Real.norm_of_nonneg hR.le, ← mul_assoc,
    ENNReal.toReal_div, ENNReal.toReal_one, Real.inv_rpow (pow_nonneg hR.le _), ← Real.rpow_natCast,
    ← Real.rpow_mul hR.le, Real.rpow_sub hR, Real.rpow_one, one_div, div_eq_mul_inv, div_eq_mul_inv]

end DeGiorgi
