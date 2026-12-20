/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.AbsLinearLogSumExp
public import ReasLib.Analysis.Convex.SeminormSmooth.Hessian
public import ReasLib.Analysis.Matrix.EuclideanSeminorm
import Mathlib.Tactic.Positivity

/-!
# Smoothness of symmetric log-sum-exp in matrix norms

Symmetric log-sum-exp smooths the maximum of the absolute values of finitely many linear
forms. If the representing vectors have dual matrix norm at most `ν √n`, its Hessian
quadratic form is bounded by `ν² n / μ` times the squared primal matrix norm of the
direction. The smoothing is convex and its gradient is Lipschitz from the primal norm
to the dual norm with the same constant.

## References

* Yurii Nesterov, *Lectures on Convex Optimization*, second edition (2018), Chapter 7.
-/

public section

open scoped BigOperators Gradient PositiveDefMatrixNorm SmoothConvex

variable {m n : ℕ}

/-- A pointwise dual matrix-norm bound of `ν √n` controls the squared directional pairing
by `ν² n` times the squared primal norm of the direction. -/
private theorem sq_inner_le_weighted_dual_bound
    (a : Fin m → EuclideanSpace ℝ (Fin n))
    (G : {G : Matrix (Fin n) (Fin n) ℝ // G.PosDef}) {ν : ℝ}
    (ha : ∀ i, ‖a i‖[G,*] ≤ ν * Real.sqrt n) (h : EuclideanSpace ℝ (Fin n)) (i : Fin m) :
    inner ℝ (a i) h ^ 2 ≤ (ν ^ 2 * (n : ℝ)) * ‖h‖[G] ^ 2 := by
  have habs : |inner ℝ (a i) h| ≤ (ν * Real.sqrt n) * ‖h‖[G] :=
    (Seminorm.abs_inner_le_dualNorm_mul (p := positiveDefMatrixNorm G.1 G.2) h (a i)).trans
      (mul_le_mul_of_nonneg_right (ha i) (by positivity))
  calc
    inner ℝ (a i) h ^ 2 ≤ ((ν * Real.sqrt n) * ‖h‖[G]) ^ 2 :=
      sq_le_sq.mpr (habs.trans (le_abs_self _))
    _ = (ν ^ 2 * (n : ℝ)) * ‖h‖[G] ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ n)]

/-- If each vector of a finite family has dual matrix norm at most `ν √n`, the Hessian
quadratic form of its symmetric log-sum-exp smoothing with positive parameter `μ` is
bounded above by `ν² n / μ` times the squared primal matrix norm of the direction. -/
theorem absLinearLogSumExp_hessian_quadraticForm_le
    (a : Fin m → EuclideanSpace ℝ (Fin n))
    (G : {G : Matrix (Fin n) (Fin n) ℝ // G.PosDef}) {ν : ℝ}
    (μ : {μ : ℝ // 0 < μ}) (ha : ∀ i, ‖a i‖[G,*] ≤ ν * Real.sqrt n)
    (x h : EuclideanSpace ℝ (Fin n)) :
    inner ℝ (hessian (absLinearLogSumExp μ a) x h) h ≤
      ((ν ^ 2 * (n : ℝ)) / (μ : ℝ)) * ‖h‖[G] ^ 2 := by
  rcases isEmpty_or_nonempty (Fin m) with hm | hm
  · rw [absLinearLogSumExp_eq_zero_of_isEmpty μ a hm, hessian_def, gradient_fun_const']
    have hcoef : 0 ≤ (ν ^ 2 * (n : ℝ)) / (μ : ℝ) :=
      div_nonneg (mul_nonneg (sq_nonneg ν) (by positivity)) μ.property.le
    simpa using mul_nonneg hcoef (sq_nonneg ‖h‖[G])
  · let ω := absLinearLogSumExpOmega μ a x
    let coeff := (ν ^ 2 * (n : ℝ)) * ‖h‖[G] ^ 2
    have hω : 0 < ω := absLinearLogSumExpOmega_pos μ a (nonempty := hm) x
    have hmoment :
        ∑ i, (inner ℝ (a i) h ^ 2 / ω) * absLinearLogSumExpPairWeight μ a i x ≤ coeff := by
      calc
        _ ≤ ∑ i, (coeff / ω) * absLinearLogSumExpPairWeight μ a i x := by
          refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right ?_ ?_
          · exact div_le_div_of_nonneg_right (sq_inner_le_weighted_dual_bound a G ha h i) hω.le
          · rw [absLinearLogSumExpPairWeight_eq]
            positivity
        _ = (coeff / ω) * ∑ i, absLinearLogSumExpPairWeight μ a i x := by
          rw [Finset.mul_sum]
        _ = (coeff / ω) * ω :=
          congrArg ((coeff / ω) * ·) (absLinearLogSumExpOmega_eq μ a x).symm
        _ = coeff := div_mul_cancel₀ _ hω.ne'
    rw [absLinearLogSumExp_hessian_quadraticForm_eq]
    have hμ : 0 ≤ 1 / (μ : ℝ) := one_div_nonneg.mpr μ.property.le
    calc
      _ ≤ (1 / (μ : ℝ)) *
          ∑ i, (inner ℝ (a i) h ^ 2 / ω) * absLinearLogSumExpPairWeight μ a i x :=
        sub_le_self _ (mul_nonneg hμ (sq_nonneg _))
      _ ≤ (1 / (μ : ℝ)) * coeff := mul_le_mul_of_nonneg_left hmoment hμ
      _ = ((ν ^ 2 * (n : ℝ)) / (μ : ℝ)) * ‖h‖[G] ^ 2 := by
        simp only [coeff, div_eq_mul_inv, one_mul]
        ac_rfl

/-- Under the pointwise dual matrix-norm bound `ν √n`, symmetric log-sum-exp smoothing
with parameter `μ > 0` is convex and smooth in the primal matrix norm with constant
`ν² n / μ`. -/
theorem absLinearLogSumExp_mem_F11_matrixNorm
    (a : Fin m → EuclideanSpace ℝ (Fin n))
    (G : {G : Matrix (Fin n) (Fin n) ℝ // G.PosDef}) {ν : ℝ}
    (μ : {μ : ℝ // 0 < μ}) (ha : ∀ i, ‖a i‖[G,*] ≤ ν * Real.sqrt n) :
    absLinearLogSumExp μ a ∈
      Set.ofPred (ConvexC1SeminormSmooth (positiveDefMatrixNorm G.1 G.2)
        (Real.toNNReal ((ν ^ 2 * (n : ℝ)) / (μ : ℝ)))) := by
  have hcoef : 0 ≤ (ν ^ 2 * (n : ℝ)) / (μ : ℝ) :=
    div_nonneg (mul_nonneg (sq_nonneg ν) (by positivity)) μ.property.le
  refine (convexC1SeminormSmooth_iff_hessian_quadratic_form_bounded
    (hf_C2 := absLinearLogSumExp_contDiff μ a)).2 ?_
  intro x h
  refine ⟨absLinearLogSumExp_hessian_quadraticForm_nonneg a μ x h, ?_⟩
  simpa only [Real.coe_toNNReal _ hcoef] using
    absLinearLogSumExp_hessian_quadraticForm_le a G μ ha x h

/-- If each vector has dual matrix norm at most `ν √n`, the gradient of symmetric log-sum-exp
smoothing with parameter `μ > 0` is Lipschitz from the primal matrix norm to the dual matrix
norm with constant `ν² n / μ`. -/
theorem absLinearLogSumExp_dual_gradient_sub_le
    (a : Fin m → EuclideanSpace ℝ (Fin n))
    (G : {G : Matrix (Fin n) (Fin n) ℝ // G.PosDef}) {ν : ℝ}
    (μ : {μ : ℝ // 0 < μ}) (ha : ∀ i, ‖a i‖[G,*] ≤ ν * Real.sqrt n)
    (x y : EuclideanSpace ℝ (Fin n)) :
    ‖∇ (absLinearLogSumExp μ a) x - ∇ (absLinearLogSumExp μ a) y‖[G,*] ≤
      ((ν ^ 2 * (n : ℝ)) / (μ : ℝ)) * ‖x - y‖[G] := by
  have hcoef : 0 ≤ (ν ^ 2 * (n : ℝ)) / (μ : ℝ) :=
    div_nonneg (mul_nonneg (sq_nonneg ν) (by positivity)) μ.property.le
  have hf := absLinearLogSumExp_mem_F11_matrixNorm a G μ ha
  simpa only [Real.coe_toNNReal _ hcoef] using hf.dualNorm_gradient_sub_le x y
