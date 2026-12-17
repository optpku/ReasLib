/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import ReasLib.Analysis.Matrix.SpectralSeriesDerivatives
import Mathlib.Tactic.Ring

/-!
# Hessian bound for a spectral sum with nonnegative higher coefficients
-/
public section

noncomputable section

open Filter Topology FormalMultilinearSeries RealSymmetricMatrixSpace
open scoped MatrixOrder Matrix.Norms.L2Operator RealSymmetricMatrixSpace ENNReal

namespace AnalyticSymmetricSpectralFunction

variable {n : ℕ}
local notation "Mat" => Matrix (Fin n) (Fin n) ℝ
local notation "Symm" => selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ)

attribute [local instance 3100] symmetricMatrixNormedAddCommGroup symmetricMatrixNormedSpace

local instance (priority := 3200) symmSemiBound : SeminormedAddCommGroup Symm :=
  symmetricMatrixNormedAddCommGroup.toSeminormedAddCommGroup


variable (Φ : AnalyticSymmetricSpectralFunction)

/-- Ordered eigenvalues of the matrix absolute value. -/
@[expose] def absEigenvalues (Y : Symm) : Fin n → ℝ :=
  (mem_iff_isSymm.mp (RealSymmetricMatrixSpace.abs Y).property).isHermitian_of_real.eigenvalues

private theorem absEigenvalues_eq (Y : Symm) : absEigenvalues Y =
    (Matrix.nonneg_iff_posSemidef.mp (CFC.abs_nonneg Y.val)).isHermitian.eigenvalues := by
  rfl

private theorem scaled_trace_le (m : ℕ) (X H : Symm) :
    Φ.coeff m * iteratedFDeriv ℝ 2 (π[m] : Symm → ℝ) X ![H,H] ≤
      ∑ i : Fin n, Φ.coeff m * ((m*(m-1) : ℕ) : ℝ) * absEigenvalues X i ^ (m-2) *
        absEigenvalues H i ^ 2 := by
  rcases m with _ | _ | m
  · have ez : (π[0] : Symm → ℝ) = fun _ => (n:ℝ) := by
      funext Y
      simp [powerTrace_def]
    simp [ez, iteratedFDeriv_const_of_ne two_ne_zero]
  · rw [powerTrace_iteratedFDeriv_two_eq_frobenius_sum 1 le_rfl]
    simp
  · have h := mul_le_mul_of_nonneg_left
      (iteratedFDeriv_two_powerTrace_le_absEigenvaluePairing (m+2) X H)
      (Φ.coeff_nonneg (m+2) (by omega))
    refine h.trans (le_of_eq ?_)
    rw [absEigenvalues_eq, absEigenvalues_eq, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring

/-- For nonnegative coefficients of degree at least two, the Hessian of the
spectral sum is bounded by the pairing of the scalar second derivatives on
the absolute spectrum with the squared absolute eigenvalues of the direction. -/
theorem hessian_le_absEigenvalues (X H : Symm) (hx : X ∈ Φ.dom) :
    iteratedFDeriv ℝ 2 Φ.matrixFun X ![H,H] ≤
      ∑ i : Fin n, iteratedDeriv 2 Φ.scalarFun (absEigenvalues X i) * absEigenvalues H i ^ 2 := by
  by_cases hn : n = 0
  · letI : IsEmpty (Fin n) := by rw [hn]; infer_instance
    have hz : H = 0 := Subsingleton.elim _ _
    have e : ![H,H] = fun _ : Fin 2 => (0:Symm) := by
      rw [hz]; funext i; fin_cases i <;> rfl
    rw [e, ContinuousMultilinearMap.map_coord_zero _ 0 rfl]
    simp
  letI : NeZero n := ⟨hn⟩
  have hi (i : Fin n) :
      HasSum (fun m => Φ.coeff m * ((m*(m-1) : ℕ) : ℝ) * absEigenvalues X i ^ (m-2) *
        absEigenvalues H i ^ 2)
        (iteratedDeriv 2 Φ.scalarFun (absEigenvalues X i) * absEigenvalues H i ^ 2) := by
    have hm : absEigenvalues X i ∈ Φ.scalarDom := Φ.mem_dom_iff.mp (Φ.abs_mem_dom hx) i
    rw [scalarDom, Metric.mem_eball, edist_zero_right] at hm
    exact (hasSum_ofScalars_second (a := Φ.coeff) (x := absEigenvalues X i) hm).mul_right _
  exact hasSum_le (fun k => Φ.scaled_trace_le k X H) (Φ.hasSum_matrix_hessian hx H)
    (hasSum_sum (s := Finset.univ) fun i _ => hi i)

end AnalyticSymmetricSpectralFunction
