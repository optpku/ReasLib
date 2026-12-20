/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Integration.Measure.Jacobian.Derivative
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
import Mathlib.Analysis.Matrix.Normed

noncomputable section

open scoped ContDiff Matrix.Norms.Elementwise

namespace Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem fderiv_det_apply (A B : Matrix ι ι ℝ) :
    fderiv ℝ det A B = trace (adjugate A * B) := by
  exact fderiv_det_apply_eq_trace ℝ A B

theorem fderiv_sqrt_det_apply (A B : Matrix ι ι ℝ) (hpos : 0 < A.det) :
    fderiv ℝ (fun C : Matrix ι ι ℝ => Real.sqrt C.det) A B =
      (1 / 2) * trace (A⁻¹ * B) * Real.sqrt A.det := by
  have hd := (contDiff_det (𝕜 := ℝ) (n := 1)).differentiable (by simp) A
  refine (congrArg (fun L : Matrix ι ι ℝ →L[ℝ] ℝ => L B) (hd.hasFDerivAt.sqrt hpos.ne').fderiv).trans ?_
  change 1 / (2 * Real.sqrt A.det) * fderiv ℝ det A B = _
  rw [fderiv_det_apply, adjugate_eq_det_smul_inv hpos.ne'.isUnit, smul_mul, trace_smul, smul_eq_mul]
  have hne := Real.sqrt_ne_zero'.mpr hpos
  field_simp
  rw [Real.sq_sqrt hpos.le]

theorem iteratedDeriv_two_sqrt_det_of_deriv_eq_zero
    {G : ℝ → Matrix ι ι ℝ} {t : ℝ} (hG : ContDiffAt ℝ 2 G t)
    (hzero : deriv G t = 0) (hpos : 0 < (G t).det) :
    iteratedDeriv 2 (fun s => Real.sqrt (G s).det) t =
      (1 / 2) * trace ((G t)⁻¹ * iteratedDeriv 2 G t) * Real.sqrt (G t).det := by
  have houter := (contDiff_det (𝕜 := ℝ) (n := 2)).contDiffAt.sqrt hpos.ne'
  have h := iteratedDeriv_vcomp_two houter hG
  let B := iteratedFDeriv ℝ 2 (fun C : Matrix ι ι ℝ => Real.sqrt C.det) (G t)
  have hvanish : B (fun _ => deriv G t) = 0 :=
    (congrArg (fun v : Matrix ι ι ℝ => B (fun _ => v)) hzero).trans B.map_zero
  refine h.trans ?_
  exact (congrArg (fun v : ℝ =>
    v + fderiv ℝ (fun C : Matrix ι ι ℝ => Real.sqrt C.det) (G t) (iteratedDeriv 2 G t))
    hvanish).trans ((zero_add _).trans (fderiv_sqrt_det_apply _ _ hpos))

end Matrix
