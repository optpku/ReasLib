/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Matrix.SpectralSmoothing
public import ReasLib.Analysis.Matrix.TraceExp.SecondDerivative

/-! # Hessian bound for the spectral log-sum-exp potential -/

public section

noncomputable section

open Matrix NormedSpace

variable {n : ℕ}

namespace RealSymmetricMatrixSpace.Smoothing

section Frobenius

open scoped Matrix.Norms.Frobenius

/-- In dimension zero the potential is twice continuously differentiable and its Hessian
is bounded above by the squared Frobenius norm of the direction. -/
private theorem logSumExp_contDiff_two_and_hessian_le_zero_dim :
    ContDiff ℝ 2 (entropySmoothing (n := 0)) ∧
      ∀ X H : (selfAdjointMatricesSubmodule (1 : Matrix (Fin 0) (Fin 0) ℝ)),
        (iteratedFDeriv ℝ 2 (entropySmoothing (n := 0)) X) ![H, H] ≤
          (‖((H : Matrix (Fin 0) (Fin 0) ℝ))‖) ^ (2 : ℕ) := by
  constructor
  · -- Rewriting to the constant map puts the smoothness claim on the standard `C²` surface.
    rw [RealSymmetricMatrixSpace.Smoothing.logSumExp_eq_zero_dim]
    simpa using (contDiff_const : ContDiff ℝ 2 (fun _ : (selfAdjointMatricesSubmodule (1 : Matrix (Fin 0) (Fin 0) ℝ)) ↦ (0 : ℝ)))
  · intro X H
    -- The Hessian of a constant map vanishes, and the Frobenius norm is nonnegative.
    rw [RealSymmetricMatrixSpace.Smoothing.logSumExp_eq_zero_dim]
    simp

end Frobenius

end RealSymmetricMatrixSpace.Smoothing

section L2Operator

open scoped Matrix.Norms.L2Operator

-- Local instance justification (instance diamond): the global Frobenius normed group competes with the inherited submodule group. Select the group induced by the ambient L² operator norm for the Fréchet derivative.
local instance symmetricL2NormedAddCommGroup : NormedAddCommGroup (selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ)) :=
  @Submodule.normedAddCommGroup ℝ _ _ Matrix.instL2OpNormedAddCommGroup _
    (selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ))

-- Local instance justification (instance diamond): the global Frobenius normed space uses the Frobenius group. Select the submodule action bounded for the same ambient L² operator norm as the group above.
local instance symmetricL2NormedSpace : NormedSpace ℝ (selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ)) :=
  @Submodule.normedSpace ℝ ℝ _ _ _ _
    Matrix.instL2OpNormedAddCommGroup.toSeminormedAddCommGroup
    Matrix.instL2OpNormedSpace _ _ (selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ))

namespace RealSymmetricMatrixSpace.Smoothing

/-- Conjugating the affine trace-exponential slice into the
eigenbasis of `X` rewrites it as the ambient diagonal slice. -/
private theorem spectralSlice_eq_diagLogTraceExp
    {n : ℕ} (X H : (selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ))) :
    let hX : (X : Matrix (Fin n) (Fin n) ℝ).IsHermitian := (RealSymmetricMatrixSpace.mem_iff_isSymm.mp X.property).isHermitian_of_real
    let U : Matrix.unitaryGroup (Fin n) ℝ := hX.eigenvectorUnitary
    let K : Matrix (Fin n) (Fin n) ℝ :=
      star (U : Matrix (Fin n) (Fin n) ℝ) * (H : Matrix (Fin n) (Fin n) ℝ) *
        (U : Matrix (Fin n) (Fin n) ℝ)
    (fun t : ℝ ↦ Real.log (Matrix.trace (exp (((X + t • H) : Matrix (Fin n) (Fin n) ℝ)))))
      =
    fun t : ℝ ↦ Real.log (Matrix.trace (exp (Matrix.diagonal hX.eigenvalues + t • K))) := by
  let hX : (X : Matrix (Fin n) (Fin n) ℝ).IsHermitian := (RealSymmetricMatrixSpace.mem_iff_isSymm.mp X.property).isHermitian_of_real
  let U : Matrix.unitaryGroup (Fin n) ℝ := hX.eigenvectorUnitary
  let K : Matrix (Fin n) (Fin n) ℝ :=
    star (U : Matrix (Fin n) (Fin n) ℝ) * (H : Matrix (Fin n) (Fin n) ℝ) *
      (U : Matrix (Fin n) (Fin n) ℝ)
  funext t
  let A : Matrix (Fin n) (Fin n) ℝ :=
    (((X + t • H) : Matrix (Fin n) (Fin n) ℝ))
  have hXdiag :
      ((Unitary.conjStarAlgAut ℝ (Matrix (Fin n) (Fin n) ℝ)) (star U))
          (X : Matrix (Fin n) (Fin n) ℝ) =
        Matrix.diagonal hX.eigenvalues := by
    simpa [U] using hX.conjStarAlgAut_star_eigenvectorUnitary
  have hHconj :
      ((Unitary.conjStarAlgAut ℝ (Matrix (Fin n) (Fin n) ℝ)) (star U))
          (H : Matrix (Fin n) (Fin n) ℝ) = K := by
    simp [K, U, Unitary.conjStarAlgAut_apply, Matrix.mul_assoc]
  have hslice :
      star (U : Matrix (Fin n) (Fin n) ℝ) * A * (U : Matrix (Fin n) (Fin n) ℝ) =
        Matrix.diagonal hX.eigenvalues + t • K := by
    have hsliceMap :
        ((Unitary.conjStarAlgAut ℝ (Matrix (Fin n) (Fin n) ℝ)) (star U)) A =
          Matrix.diagonal hX.eigenvalues + t • K := by
      rw [show A =
        (X : Matrix (Fin n) (Fin n) ℝ) + t • (H : Matrix (Fin n) (Fin n) ℝ) by rfl]
      rw [map_add, map_smul, hXdiag, hHconj]
    simpa [A, U, Unitary.conjStarAlgAut_apply, Matrix.mul_assoc] using hsliceMap
  have hexpConj :
      exp (star (U : Matrix (Fin n) (Fin n) ℝ) * A * (U : Matrix (Fin n) (Fin n) ℝ)) =
        star (U : Matrix (Fin n) (Fin n) ℝ) * exp A * (U : Matrix (Fin n) (Fin n) ℝ) := by
    simpa [Matrix.mul_assoc] using
      Matrix.exp_units_conj' (Unitary.toUnits U) A
  have htraceConj :
      Matrix.trace (star (U : Matrix (Fin n) (Fin n) ℝ) * exp A * (U : Matrix (Fin n) (Fin n) ℝ)) =
        Matrix.trace (exp A) := by
    simpa [Matrix.mul_assoc] using
      Matrix.trace_units_conj' (Unitary.toUnits U) (exp A)
  have htrace :
      Matrix.trace (exp A) =
        Matrix.trace (exp (Matrix.diagonal hX.eigenvalues + t • K)) := by
    calc
      Matrix.trace (exp A)
          = Matrix.trace
              (star (U : Matrix (Fin n) (Fin n) ℝ) * exp A * (U : Matrix (Fin n) (Fin n) ℝ)) := by
                  symm
                  exact htraceConj
      _ =
          Matrix.trace
            (exp (star (U : Matrix (Fin n) (Fin n) ℝ) * A * (U : Matrix (Fin n) (Fin n) ℝ))) := by
            rw [← hexpConj]
      _ = Matrix.trace (exp (Matrix.diagonal hX.eigenvalues + t • K)) := by
            simp [hslice]
  -- The scalar slice equality is exactly the trace equality transported through `Real.log`.
  simpa [A, hX, U, K] using congrArg Real.log htrace

/-- For the Euclidean operator norm, the trace of the exponential is twice continuously
differentiable on ambient real square matrices. -/
private theorem contDiff_two_trace_exp_ambient_l2 :
    ContDiff ℝ 2 (fun A : Matrix (Fin n) (Fin n) ℝ ↦ Matrix.trace (exp A)) := by
  let traceMap := (Matrix.traceLinearMap (n := Fin n) (α := ℝ) (R := ℝ)).toContinuousLinearMap
  have hexp : AnalyticOnNhd ℝ (exp : (Matrix (Fin n) (Fin n) ℝ) → (Matrix (Fin n) (Fin n) ℝ)) Set.univ :=
    fun A _ ↦ NormedSpace.exp_analytic (𝕂 := ℝ) (𝔸 := Matrix (Fin n) (Fin n) ℝ) A
  change ContDiff ℝ 2 (fun A : Matrix (Fin n) (Fin n) ℝ ↦ traceMap (exp A))
  exact traceMap.contDiff.comp (hexp.contDiff : ContDiff ℝ 2 _)

/-- The trace of the exponential is twice continuously differentiable on the real symmetric
submodule with its inherited Euclidean operator norm. -/
private theorem contDiff_two_trace_exp_l2 :
    ContDiff ℝ 2 (fun X : (selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ)) ↦ Matrix.trace (exp (X : Matrix (Fin n) (Fin n) ℝ))) := by
  -- Bundle the inclusion using the topologies from the selected normed spaces.
  let bundle {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ E]
      (f : E →ₗ[ℝ] F) : E →L[ℝ] F :=
    f.toContinuousLinearMap
  let inclusion := bundle
    (selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ)).subtype
  change ContDiff ℝ 2 (fun X ↦ Matrix.trace (exp (inclusion X)))
  exact (contDiff_two_trace_exp_ambient_l2 (n := n)).comp inclusion.contDiff

/-- In positive dimension the potential is twice continuously differentiable on the real
symmetric submodule with the inherited Euclidean operator norm. -/
private theorem contDiff_two_logSumExp_l2_of_pos
    {n : ℕ} (hn : 0 < n) :
    ContDiff ℝ 2 (entropySmoothing (n := n)) := by
  rw [RealSymmetricMatrixSpace.Smoothing.logSumExp_eq_log_trace_exp_fun]
  refine ContDiff.log (contDiff_two_trace_exp_l2 (n := n)) ?_
  intro X
  exact (RealSymmetricMatrixSpace.trace_exp_pos hn X).ne'

/-- In positive dimension the Hessian of the spectral potential in a symmetric direction
is bounded above by the squared Euclidean operator norm of the direction. -/
private theorem logSumExp_hessian_le_l2_opNorm_sq_of_pos
    {n : ℕ} [Nonempty (Fin n)] (hn : 0 < n) (X H : (selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ))) :
    (iteratedFDeriv ℝ 2 (entropySmoothing (n := n)) X) ![H, H] ≤
      (‖((H : Matrix (Fin n) (Fin n) ℝ))‖) ^ (2 : ℕ) := by
  let hX : (X : Matrix (Fin n) (Fin n) ℝ).IsHermitian := (RealSymmetricMatrixSpace.mem_iff_isSymm.mp X.property).isHermitian_of_real
  let U : Matrix.unitaryGroup (Fin n) ℝ := hX.eigenvectorUnitary
  let K : Matrix (Fin n) (Fin n) ℝ :=
    star (U : Matrix (Fin n) (Fin n) ℝ) * (H : Matrix (Fin n) (Fin n) ℝ) *
      (U : Matrix (Fin n) (Fin n) ℝ)
  have hcont : ContDiffAt ℝ 2 (entropySmoothing (n := n)) X := by
    exact (contDiff_two_logSumExp_l2_of_pos hn).contDiffAt
  have hslice :
      (iteratedFDeriv ℝ 2 (entropySmoothing (n := n)) X) ![H, H] =
        iteratedDeriv 2 (fun t : ℝ ↦ entropySmoothing (X + t • H)) 0 := by
    exact (secondDirectionalDerivative_eq_iteratedFDeriv (u := H) hcont).symm
  have htraceSlice :
      iteratedDeriv 2 (fun t : ℝ ↦ entropySmoothing (X + t • H)) 0 =
        iteratedDeriv 2
          (fun t : ℝ ↦
            Real.log
              (Matrix.trace (exp (((X + t • H) : Matrix (Fin n) (Fin n) ℝ))))) 0 := by
    -- Rewrite the scalar slice pointwise through the trace-exponential presentation.
    congr 1
    ext t
    simpa using entropySmoothing_eq_log_trace_exp (X + t • H)
  have hdiagSlice :
      iteratedDeriv 2
          (fun t : ℝ ↦
            Real.log
              (Matrix.trace (exp (((X + t • H) : Matrix (Fin n) (Fin n) ℝ))))) 0 =
        iteratedDeriv 2
          (fun t : ℝ ↦
            Real.log (Matrix.trace (exp (Matrix.diagonal hX.eigenvalues + t • K)))) 0 := by
    -- Diagonalize the whole scalar slice in the fixed eigenbasis of `X`.
    exact congrArg (fun f : ℝ → ℝ ↦ iteratedDeriv 2 f 0)
      (spectralSlice_eq_diagLogTraceExp X H)
  have hdiagBound :
      iteratedDeriv 2
          (fun t : ℝ ↦
            Real.log (Matrix.trace (exp (Matrix.diagonal hX.eigenvalues + t • K)))) 0 ≤
        ‖K‖ ^ (2 : ℕ) := by
    simpa using
      Matrix.iteratedDeriv_two_log_trace_exp_diagonal_line_le_l2_opNorm_sq
        hX.eigenvalues K
        (by
          -- The conjugated direction stays symmetric in the chosen eigenbasis of `X`.
          exact (Matrix.isHermitian_iff_isSymm.mp
            (Matrix.isHermitian_conjTranspose_mul_mul
              (U : Matrix (Fin n) (Fin n) ℝ) ((RealSymmetricMatrixSpace.mem_iff_isSymm.mp H.property).isHermitian_of_real))).eq)
  have hnormK : ‖K‖ = ‖((H : Matrix (Fin n) (Fin n) ℝ))‖ := by
    -- Unitary conjugation preserves the ambient operator norm.
    simpa [K, U] using
      Matrix.l2_opNorm_star_mul_mul_unitary U (H : Matrix (Fin n) (Fin n) ℝ)
  calc
    (iteratedFDeriv ℝ 2 (entropySmoothing (n := n)) X) ![H, H]
        = iteratedDeriv 2 (fun t : ℝ ↦ entropySmoothing (X + t • H)) 0 := hslice
    _ =
        iteratedDeriv 2
          (fun t : ℝ ↦
            Real.log
              (Matrix.trace (exp (((X + t • H) : Matrix (Fin n) (Fin n) ℝ))))) 0 :=
        htraceSlice
    _ =
        iteratedDeriv 2
          (fun t : ℝ ↦
            Real.log (Matrix.trace (exp (Matrix.diagonal hX.eigenvalues + t • K)))) 0 :=
        hdiagSlice
    _ ≤ ‖K‖ ^ (2 : ℕ) := hdiagBound
    _ = (‖((H : Matrix (Fin n) (Fin n) ℝ))‖) ^ (2 : ℕ) := by
        rw [hnormK]

/-- In positive dimension, the entropy smoothing is `C²` and its
Hessian quadratic form is bounded by the squared ambient matrix operator norm. -/
private theorem contDiff_two_and_hessian_logSumExp_le_l2_opNorm_sq_of_pos
    {n : ℕ} [Nonempty (Fin n)] (hn : 0 < n) :
    ContDiff ℝ 2 (entropySmoothing (n := n)) ∧
      ∀ X H : (selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ)),
        (iteratedFDeriv ℝ 2 (entropySmoothing (n := n)) X) ![H, H] ≤
          (‖((H : Matrix (Fin n) (Fin n) ℝ))‖) ^ (2 : ℕ) := by
  constructor
  · -- The smoothness half is already isolated through the trace-exponential representation.
    exact contDiff_two_logSumExp_l2_of_pos hn
  · intro X H
    exact logSumExp_hessian_le_l2_opNorm_sq_of_pos hn X H

end RealSymmetricMatrixSpace.Smoothing

/-- The entropy-smoothing potential is twice continuously differentiable in every finite
dimension. Its Hessian in any symmetric direction is bounded above by the squared Euclidean
operator norm of that direction, with derivatives taken in the inherited operator norm. -/
theorem entropySmoothing_contDiff_and_hessianQuadraticForm_le (n : ℕ) :
    ContDiff ℝ 2 (entropySmoothing (n := n)) ∧
      ∀ X H : (selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ)),
        (iteratedFDeriv ℝ 2 (entropySmoothing (n := n)) X) ![H, H] ≤
          (‖((H : Matrix (Fin n) (Fin n) ℝ))‖) ^ (2 : ℕ) := by
  cases n with
  | zero =>
    constructor
    · rw [RealSymmetricMatrixSpace.Smoothing.logSumExp_eq_zero_dim]
      exact contDiff_const
    · intro X H
      rw [RealSymmetricMatrixSpace.Smoothing.logSumExp_eq_zero_dim]
      simp
  | succ n =>
    exact RealSymmetricMatrixSpace.Smoothing.contDiff_two_and_hessian_logSumExp_le_l2_opNorm_sq_of_pos
      (Nat.succ_pos n)

end L2Operator
