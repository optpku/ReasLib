/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import ReasLib.Analysis.Calculus.AlgebraPowerSeries
public import ReasLib.Analysis.Matrix.SpectralPowerSeries
public import ReasLib.Analysis.Matrix.PowerTrace
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Tactic.NormNum

/-!
# Hessian expansion for a spectral power series

The inclusion from the Frobenius space of symmetric matrices into the matrix
algebra with the operator norm is continuous by finite dimensionality.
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

local instance (priority := 3200) symmSemi : SeminormedAddCommGroup Symm :=
  symmetricMatrixNormedAddCommGroup.toSeminormedAddCommGroup

private def inclusion : Symm →L[ℝ] Mat :=
  (Submodule.subtype Symm).toContinuousLinearMap

private def tr : Mat →L[ℝ] ℝ :=
  (Matrix.traceLinearMap (Fin n) ℝ ℝ).toContinuousLinearMap

variable (Φ : AnalyticSymmetricSpectralFunction) {X : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ)}

/-- Unitary diagonalization identifies the operator norm with the maximum
absolute eigenvalue. -/
private theorem opnorm_eq (X : Symm) :
    ‖X.val‖ = ‖(mem_iff_isSymm.mp X.property).isHermitian_of_real.eigenvalues‖ := by
  let he := (mem_iff_isSymm.mp X.property).isHermitian_of_real
  let U := he.eigenvectorUnitary
  have hd : star U.val * X.val * U.val = Matrix.diagonal he.eigenvalues := by
    simpa [U] using he.conjStarAlgAut_star_eigenvectorUnitary
  rw [← Matrix.l2_opNorm_diagonal, ← hd]
  rw [CStarRing.norm_mul_coe_unitary]
  exact (CStarRing.norm_coe_unitary_mul (star U) X.val).symm

/-- The operator norm lies in the open scalar convergence ball. -/
theorem opnorm_lt_radius (h : X ∈ Φ.dom) :
    (‖X.val‖₊ : ℝ≥0∞) < Φ.radius := by
  by_cases ht : Φ.radius = ⊤
  · rw [ht]; exact ENNReal.coe_lt_top
  have hp := ENNReal.toReal_pos Φ.radius_pos.ne' ht
  rw [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_lt_iff_lt_toReal (by positivity) ht,
    coe_nnnorm, opnorm_eq]
  apply (pi_norm_lt_iff hp).mpr
  intro i
  have hi := Φ.mem_dom_iff.mp h i
  rw [scalarDom, Metric.mem_eball, edist_zero_right, ← ofReal_norm] at hi
  exact (ENNReal.ofReal_lt_iff_lt_toReal (by positivity) ht).mp hi

theorem mem_dom_of_opnorm_lt_radius (h : (‖X.val‖₊ : ℝ≥0∞) < Φ.radius) :
    X ∈ Φ.dom := by
  apply Φ.mem_dom_iff.mpr
  intro i
  letI : Nonempty (Fin n) := ⟨i⟩
  have he := (mem_iff_isSymm.mp X.property).isHermitian_of_real
  have hs : he.eigenvalues i ∈ spectrum ℝ X.val := by
    rw [he.spectrum_real_eq_range_eigenvalues]
    exact ⟨i, rfl⟩
  have hl : ‖he.eigenvalues i‖₊ ≤ ‖X.val‖₊ :=
    NNReal.coe_le_coe.mp (spectrum.norm_le_norm_of_mem hs)
  simpa [scalarDom, Metric.mem_eball, edist_zero_right] using!
    (lt_of_le_of_lt (ENNReal.coe_le_coe.mpr hl) h)

theorem abs_mem_dom (h : X ∈ Φ.dom) :
    RealSymmetricMatrixSpace.abs X ∈ Φ.dom := by
  apply Φ.mem_dom_of_opnorm_lt_radius
  have he : ‖(RealSymmetricMatrixSpace.abs X).val‖₊ = ‖X.val‖₊ := by
    apply NNReal.eq
    simp only [coe_nnnorm, coe_abs, CFC.norm_abs]
  rw [he]
  exact Φ.opnorm_lt_radius h

private theorem eq_trace [NeZero n] (h : (‖X.val‖₊ : ℝ≥0∞) < Φ.radius) :
    Φ.matrixFun X = tr ((ofScalars Mat Φ.coeff).sum (inclusion X)) := by
  have he : inclusion X ∈ Metric.eball (0:Mat) (ofScalars Mat Φ.coeff).radius := by
    rw [ofScalars_radius_eq_real, Metric.mem_eball, edist_zero_right]
    exact h
  have hs := tr.hasSum ((ofScalars Mat Φ.coeff).hasSum he)
  refine (Φ.matrixFun_hasSum_powerTrace (Φ.mem_dom_of_opnorm_lt_radius h)).unique ?_
  refine hs.congr_fun ?_
  intro k
  rw [ofScalars_apply_eq, map_smul, smul_eq_mul, powerTrace_def]
  rfl

/-- Expansion of a spectral Hessian in the trace-power Hessians on the
symmetric Frobenius space. -/
theorem hasSum_matrix_hessian [NeZero n] (h : X ∈ Φ.dom) (H : Symm) :
    HasSum (fun k => Φ.coeff k * iteratedFDeriv ℝ 2 (π[k] : Symm → ℝ) X ![H,H])
      (iteratedFDeriv ℝ 2 Φ.matrixFun X ![H,H]) := by
  have hx := Φ.opnorm_lt_radius h
  have he : Φ.matrixFun =ᶠ[𝓝 X] fun Y =>
      tr ((ofScalars Mat Φ.coeff).sum (inclusion Y)) := by
    have hm : inclusion X ∈ Metric.eball (0:Mat) Φ.radius := by
      rw [Metric.mem_eball, edist_zero_right]
      exact hx
    filter_upwards [inclusion.continuous.continuousAt
      (Metric.isOpen_eball.mem_nhds hm)] with Y hY
    change inclusion Y ∈ Metric.eball (0:Mat) Φ.radius at hY
    rw [Metric.mem_eball, edist_zero_right] at hY
    exact Φ.eq_trace hY
  rw [(he.iteratedFDeriv (𝕜 := ℝ) 2).eq_of_nhds]
  have ht : (‖inclusion X‖₊ : ℝ≥0∞) < (ofScalars ℝ Φ.coeff).radius := hx
  refine (hasSum_ofScalars_linear inclusion tr ht ![H,H]).congr_fun ?_
  intro k
  rw [show (π[k] : Symm → ℝ) = fun Y => tr ((inclusion Y)^k) by
    funext Y; rw [powerTrace_def]; rfl]

end AnalyticSymmetricSpectralFunction
