/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Analysis.Matrix.DeterminantDerivative
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.PosDef

noncomputable section

open Matrix
open scoped Matrix BigOperators

namespace DifferentialGeometry
namespace Integral
namespace Measure

section Jacobi

variable {n : Type*} [Fintype n] [DecidableEq n]

lemma hasDerivAt_prod_of_entries
    (G : ℝ → Matrix n n ℝ) (G' : Matrix n n ℝ) (t : ℝ)
    (hG : ∀ i j, HasDerivAt (fun t => G t i j) (G' i j) t)
    (σ : Equiv.Perm n) :
    HasDerivAt (fun t => ∏ i, G t (σ i) i)
      (∑ k, (∏ i ∈ Finset.univ.erase k, G t (σ i) i) • G' (σ k) k) t := by
  exact HasDerivAt.fun_finsetProd fun i _ => hG (σ i) i

theorem hasDerivAt_det_of_entries
    (G : ℝ → Matrix n n ℝ) (G' : Matrix n n ℝ) (t : ℝ)
    (hG : ∀ i j, HasDerivAt (fun t => G t i j) (G' i j) t) :
    HasDerivAt (fun t => (G t).det)
      (∑ σ : Equiv.Perm n, ((Equiv.Perm.sign σ : ℤ) : ℝ) *
        ∑ k, (∏ i ∈ Finset.univ.erase k, G t (σ i) i) * G' (σ k) k) t := by
  simp_rw [Matrix.det_apply']
  exact HasDerivAt.fun_sum fun σ _ =>
    (hasDerivAt_prod_of_entries G G' t hG σ).const_mul _

open scoped Matrix.Norms.Elementwise in
theorem perm_sum_eq_trace_adjugate_mul
    (A B : Matrix n n ℝ) :
    (∑ σ : Equiv.Perm n, ((Equiv.Perm.sign σ : ℤ) : ℝ) *
        ∑ k, (∏ i ∈ Finset.univ.erase k, A (σ i) i) * B (σ k) k)
      = trace (adjugate A * B) := by
  have h : HasDerivAt (fun t : ℝ => A + t • B) B 0 :=
    (((hasDerivAt_id (0 : ℝ)).smul_const B).const_add A).congr_deriv (one_smul ℝ B)
  have he := hasDerivAt_det_of_entries (fun t : ℝ => A + t • B) B 0 (fun i j =>
    hasDerivAt_pi.mp (hasDerivAt_pi.mp h i) j)
  simpa only [zero_smul, add_zero] using he.unique h.matrix_det

theorem hasDerivAt_det_eq_trace_adjugate_mul
    (G : ℝ → Matrix n n ℝ) (G' : Matrix n n ℝ) (t : ℝ)
    (hG : ∀ i j, HasDerivAt (fun t => G t i j) (G' i j) t) :
    HasDerivAt (fun t => (G t).det)
      (trace (adjugate (G t) * G')) t := by
  have h : HasDerivAt G G' t := hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr (hG i)
  exact h.matrix_det

lemma adjugate_eq_det_smul_inv
    {A : Matrix n n ℝ} (h : IsUnit A.det) :
    adjugate A = A.det • A⁻¹ :=
  Matrix.adjugate_eq_det_smul_inv h

theorem hasDerivAt_det_eq_det_mul_trace_inv_mul
    (G : ℝ → Matrix n n ℝ) (G' : Matrix n n ℝ) (t : ℝ)
    (hG : ∀ i j, HasDerivAt (fun t => G t i j) (G' i j) t)
    (hunit : IsUnit (G t).det) :
    HasDerivAt (fun t => (G t).det)
      ((G t).det * trace ((G t)⁻¹ * G')) t := by
  have h : HasDerivAt G G' t := hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr (hG i)
  exact h.matrix_det_of_isUnit hunit

theorem hasDerivAt_sqrt_det_of_entries
    (G : ℝ → Matrix n n ℝ) (G' : Matrix n n ℝ) (t : ℝ)
    (hG : ∀ i j, HasDerivAt (fun t => G t i j) (G' i j) t)
    (hpos : 0 < (G t).det) :
    HasDerivAt (fun s => Real.sqrt (G s).det)
      ((1 / (2 * Real.sqrt (G t).det)) *
        ∑ σ : Equiv.Perm n, ((Equiv.Perm.sign σ : ℤ) : ℝ) *
          ∑ k, (∏ i ∈ Finset.univ.erase k, G t (σ i) i) * G' (σ k) k) t := by
  simpa only [div_eq_inv_mul, mul_one] using
    (hasDerivAt_det_of_entries G G' t hG).sqrt hpos.ne'

theorem hasDerivAt_sqrt_det_eq_half_trace_inv_mul
    (G : ℝ → Matrix n n ℝ) (G' : Matrix n n ℝ) (t : ℝ)
    (hG : ∀ i j, HasDerivAt (fun t => G t i j) (G' i j) t)
    (hpos : 0 < (G t).det) :
    HasDerivAt (fun s => Real.sqrt (G s).det)
      ((1 / 2) * trace ((G t)⁻¹ * G') * Real.sqrt (G t).det) t := by
  have hdet := hasDerivAt_det_eq_det_mul_trace_inv_mul G G' t hG hpos.ne'.isUnit
  refine (hdet.sqrt hpos.ne').congr_deriv ?_
  have hne := Real.sqrt_ne_zero'.mpr hpos
  rw [div_eq_iff (mul_ne_zero two_ne_zero hne)]
  linear_combination -trace ((G t)⁻¹ * G') * Real.sq_sqrt hpos.le

end Jacobi

end Measure
end Integral
end DifferentialGeometry
