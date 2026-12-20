/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Matrix.Symmetric
public import Mathlib.Analysis.Matrix.Spectrum
public import ReasLib.Analysis.Convex.LogSumExp
public import ReasLib.Analysis.Matrix.Spectrum.Extrema
public import ReasLib.Analysis.Matrix.SymmetricFrobenius
public import ReasLib.Analysis.Matrix.TraceExp
public import ReasLib.Analysis.Calculus.LineDeriv.Iterated
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Log-sum-exp smoothing of the largest eigenvalue

For a real symmetric `n × n` matrix, the scaled log-sum-exp of the
eigenvalues bounds the largest eigenvalue from above, with error at most
`μ log n` for a positive parameter `μ`. The same function is `μ` times
the logarithm of the trace of the exponential of `X / μ`. Its derivative
pairs the perturbation with the trace-normalized exponential in the
Frobenius inner product. In positive dimension the unscaled potential is
twice continuously differentiable.

## References

* Yurii Nesterov, *Introductory Lectures on Convex Optimization: A Basic Course* (2004), Chapter 6.
-/

@[expose] public section

noncomputable section

open Matrix
open scoped BigOperators

variable {n : ℕ}

/-- For a positive smoothing parameter `μ` and a real symmetric matrix `X`, the log-sum-exp
smoothing of the maximal eigenvalue is `μ log (∑ i, exp (λᵢ(X) / μ))`, where `λᵢ(X)` are
the Hermitian eigenvalue coordinates counted with multiplicity. -/
def logSumExpMaxEigenvalueSmoothing
    (μ : PosReal) (X : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ)) : ℝ :=
  (μ : ℝ) * Real.log (∑ i : Fin n, Real.exp
    ((RealSymmetricMatrixSpace.mem_iff_isSymm.mp X.property).isHermitian_of_real.eigenvalues i /
      (μ : ℝ)))

/-- The spectral smoothing at a real symmetric matrix is the positive-parameter scaled
log-sum-exp of its Hermitian eigenvalue coordinates, counted with multiplicity. -/
theorem logSumExpMaxEigenvalueSmoothing_eq
    (μ : PosReal) (X : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ)) :
    logSumExpMaxEigenvalueSmoothing μ X =
      (μ : ℝ) * Real.log (∑ i : Fin n, Real.exp
        ((RealSymmetricMatrixSpace.mem_iff_isSymm.mp X.property).isHermitian_of_real.eigenvalues i /
          (μ : ℝ))) :=
  rfl

/-- In nonzero dimension, the spectral smoothing equals the vector potential `η μ` evaluated
on the Hermitian eigenvalue coordinates of the real symmetric matrix. -/
theorem logSumExpMaxEigenvalueSmoothing_eq_eta [NeZero n]
    (μ : PosReal) (X : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ)) :
    logSumExpMaxEigenvalueSmoothing μ X =
      η μ (WithLp.toLp 2
        (RealSymmetricMatrixSpace.mem_iff_isSymm.mp X.property).isHermitian_of_real.eigenvalues) :=
  (eta_apply μ (WithLp.toLp 2
    (RealSymmetricMatrixSpace.mem_iff_isSymm.mp X.property).isHermitian_of_real.eigenvalues)).symm

/-- The unscaled spectral smoothing potential on real symmetric matrices is the log-sum-exp
of their Hermitian eigenvalues, counted with multiplicity. -/
def entropySmoothing
    (X : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ)) : ℝ :=
  logSumExp (WithLp.toLp 2
    (RealSymmetricMatrixSpace.mem_iff_isSymm.mp X.property).isHermitian_of_real.eigenvalues)

open NormedSpace
open scoped Matrix.Norms.Frobenius RealSymmetricMatrixSpace

namespace RealSymmetricMatrixSpace

/-- The normalized exponential exp (X / μ) / Trace (exp (X / μ)) as an element
of the real symmetric submodule, for positive μ. -/
def expGradient
    (μ : {μ : ℝ // 0 < μ}) (X : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ)) :
    selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ) :=
  ⟨(Matrix.trace (exp ((μ : ℝ)⁻¹ • (X : Matrix (Fin n) (Fin n) ℝ))))⁻¹ •
      exp ((μ : ℝ)⁻¹ • (X : Matrix (Fin n) (Fin n) ℝ)), by
    have h_scaled : (((μ : ℝ)⁻¹) • (X : Matrix (Fin n) (Fin n) ℝ)).IsSymm :=
      (mem_iff_isSymm.mp X.property).smul ((μ : ℝ)⁻¹)
    rw [RealSymmetricMatrixSpace.mem_iff_isSymm]
    simpa using
      (h_scaled.exp.smul
        ((Matrix.trace (exp ((μ : ℝ)⁻¹ • (X : Matrix (Fin n) (Fin n) ℝ))))⁻¹))⟩

/-- Coercing the normalized exponential to a matrix gives
Trace (exp (X / μ))⁻¹ • exp (X / μ). -/
@[simp] theorem coe_expGradient
    (μ : {μ : ℝ // 0 < μ}) (X : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ)) :
    (expGradient μ X : Matrix (Fin n) (Fin n) ℝ) =
      (Matrix.trace (exp ((μ : ℝ)⁻¹ • (X : Matrix (Fin n) (Fin n) ℝ))))⁻¹ •
        exp ((μ : ℝ)⁻¹ • (X : Matrix (Fin n) (Fin n) ℝ)) :=
  rfl

/-- The trace of the scaled exponential of a real symmetric matrix is the sum of
exp (λᵢ / μ) over its Hermitian eigenvalues counted with multiplicity. -/
theorem trace_exp_inv_smul
    (μ : {μ : ℝ // 0 < μ}) (X : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ)) :
    Matrix.trace (exp ((μ : ℝ)⁻¹ • (X : Matrix (Fin n) (Fin n) ℝ))) =
      ∑ i : Fin n, Real.exp
        ((mem_iff_isSymm.mp X.property).isHermitian_of_real.eigenvalues i / (μ : ℝ)) := by
  let hX := (mem_iff_isSymm.mp X.property).isHermitian_of_real
  let U := hX.eigenvectorUnitary
  let d : Fin n → ℝ := fun i ↦ hX.eigenvalues i / (μ : ℝ)
  have hdiag : ((μ : ℝ)⁻¹ • (X : Matrix (Fin n) (Fin n) ℝ)) =
      (U : Matrix (Fin n) (Fin n) ℝ) * Matrix.diagonal d * star (U : Matrix (Fin n) (Fin n) ℝ) := by
    have hd : (μ : ℝ)⁻¹ • (RCLike.ofReal ∘ hX.eigenvalues : Fin n → ℝ) = d := by
      funext i
      simp [d, div_eq_mul_inv, mul_comm]
    conv_lhs => rw [hX.spectral_theorem, Unitary.conjStarAlgAut_apply]
    change (μ : ℝ)⁻¹ • ((U : Matrix (Fin n) (Fin n) ℝ) *
      Matrix.diagonal (RCLike.ofReal ∘ hX.eigenvalues) * star (U : Matrix (Fin n) (Fin n) ℝ)) = _
    rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.diagonal_smul, hd]
  rw [hdiag]
  change Matrix.trace (exp ((↑(Unitary.toUnits U) : Matrix (Fin n) (Fin n) ℝ) *
    Matrix.diagonal d * (↑((Unitary.toUnits U)⁻¹) : Matrix (Fin n) (Fin n) ℝ))) = _
  rw [Matrix.exp_units_conj, Matrix.trace_units_conj, Matrix.exp_diagonal, Matrix.trace_diagonal]
  simp [d, Real.exp_eq_exp_ℝ]

/-- In positive dimension, the trace of exp (X / μ) for a real symmetric
matrix is strictly positive. -/
theorem trace_exp_inv_smul_pos
    (hn : 0 < n) (μ : {μ : ℝ // 0 < μ})
    (X : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ)) :
    0 < Matrix.trace (exp ((μ : ℝ)⁻¹ • (X : Matrix (Fin n) (Fin n) ℝ))) := by
  -- Rewrite the trace as the eigenvalue exponential sum and keep one positive summand.
  rw [trace_exp_inv_smul]
  let i0 : Fin n := ⟨0, hn⟩
  exact (Real.exp_pos _).trans_le
    (Finset.single_le_sum (fun i _ ↦ (Real.exp_pos _).le) (Finset.mem_univ i0))

/-- The scaled symmetric inclusion Y ↦ μ⁻¹ • Y into the ambient
matrix space as a continuous linear map. -/
private def scaledInclusion
    (μ : {μ : ℝ // 0 < μ}) :
    selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ) →L[ℝ]
      Matrix (Fin n) (Fin n) ℝ :=
  let bundle {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [FiniteDimensional ℝ E] (f : E →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ) :
      E →L[ℝ] Matrix (Fin n) (Fin n) ℝ :=
    ⟨f, f.continuous_of_finiteDimensional⟩
  bundle (((μ : ℝ)⁻¹) •
    (selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ)).subtype)

/-- The continuous inclusion sends Y to the ambient matrix μ⁻¹ • Y. -/
private theorem scaledInclusion_apply
    (μ : {μ : ℝ // 0 < μ}) (Y : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ)) :
    scaledInclusion (n := n) μ Y = ((μ : ℝ)⁻¹) • (Y : Matrix (Fin n) (Fin n) ℝ) :=
  rfl

/-- On the real symmetric submodule, the trace of the matrix exponential
scaled by the reciprocal of a positive parameter is twice continuously differentiable. -/
theorem contDiff_two_trace_exp
    (μ : {μ : ℝ // 0 < μ}) :
    ContDiff ℝ 2
      (fun Y : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ) ↦
        Matrix.trace (exp ((μ : ℝ)⁻¹ • (Y : Matrix (Fin n) (Fin n) ℝ)))) := by
  have hexpAnalytic :
      AnalyticOnNhd ℝ (exp : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ) Set.univ := by
    intro A _
    exact NormedSpace.exp_analytic (𝕂 := ℝ) A
  have hexpContDiff : ContDiff ℝ 2 (exp : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ) :=
    hexpAnalytic.contDiff
  have hscaled := (scaledInclusion (n := n) μ).contDiff (n := 2)
  have htrace := ContinuousLinearMap.contDiff (𝕜 := ℝ) (n := 2)
    (E := Matrix (Fin n) (Fin n) ℝ) (F := ℝ) (by exact traceCLM (ι := Fin n))
  -- Compose the ambient matrix exponential with the scaled inclusion and trace.
  have hcomp := htrace.comp (hexpContDiff.comp hscaled)
  convert hcomp using 1
  funext Y
  exact ((traceCLM_apply _).trans (congrArg (fun A ↦ Matrix.trace (exp A))
    (scaledInclusion_apply μ Y))).symm

/-- Along the symmetric affine line X + t • H, the derivative of
Trace (exp ((X + t • H) / μ)) at zero is μ⁻¹ * Trace (H * exp (X / μ)). -/
private theorem hasDerivAt_trace_exp_line
    (μ : {μ : ℝ // 0 < μ}) (X H : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ)) :
    HasDerivAt
      (fun t : ℝ ↦
        Matrix.trace (exp ((μ : ℝ)⁻¹ • ((X + t • H : _) : Matrix (Fin n) (Fin n) ℝ))))
      (((μ : ℝ)⁻¹) *
        Matrix.trace ((H : Matrix (Fin n) (Fin n) ℝ) * exp ((μ : ℝ)⁻¹ • (X : Matrix (Fin n) (Fin n) ℝ))))
      0 := by
  -- Apply the ambient affine-slice derivative theorem to the scaled line
  -- `A := (1 / μ) • X`, `B := (1 / μ) • H`.
  simpa [Submodule.coe_add, Submodule.coe_smul, smul_add, smul_smul,
    Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, mul_comm, mul_left_comm, mul_assoc] using!
    (Matrix.hasDerivAt_trace_exp_line_zero
      (((μ : ℝ)⁻¹) • (X : Matrix (Fin n) (Fin n) ℝ))
      (((μ : ℝ)⁻¹) • (H : Matrix (Fin n) (Fin n) ℝ)))

/-- The scaled trace-exponential is Fréchet differentiable on the real symmetric
submodule, with derivative μ⁻¹ * Trace (H * exp (X / μ)) in direction H. -/
theorem fderiv_trace_exp_spec
    (μ : {μ : ℝ // 0 < μ}) (X : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ)) :
    DifferentiableAt ℝ
      (fun Y : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ) =>
        Matrix.trace (exp ((μ : ℝ)⁻¹ • (Y : Matrix (Fin n) (Fin n) ℝ)))) X ∧
      ∀ H : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ),
        fderiv ℝ
          (fun Y : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ) =>
            Matrix.trace (exp ((μ : ℝ)⁻¹ • (Y : Matrix (Fin n) (Fin n) ℝ)))) X H =
          ((μ : ℝ)⁻¹) *
            Matrix.trace ((H : Matrix (Fin n) (Fin n) ℝ) * exp ((μ : ℝ)⁻¹ • (X : Matrix (Fin n) (Fin n) ℝ))) := by
  let g : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ) → ℝ := fun Y ↦
    Matrix.trace (exp ((μ : ℝ)⁻¹ • (Y : Matrix (Fin n) (Fin n) ℝ)))
  have hdiff := (contDiff_two_trace_exp (n := n) μ).contDiffAt (x := X)
    |>.differentiableAt (by norm_num)
  constructor
  · exact hdiff
  · intro H
    have hline :
        deriv (fun t : ℝ ↦ g (X + t • H)) 0 =
          ((μ : ℝ)⁻¹) *
            Matrix.trace ((H : Matrix (Fin n) (Fin n) ℝ) * exp ((μ : ℝ)⁻¹ • (X : Matrix (Fin n) (Fin n) ℝ))) := by
      -- The affine scalar slice already has the explicit source-facing derivative formula.
      simpa [g] using (hasDerivAt_trace_exp_line (n := n) μ X H).deriv
    -- Rewrite the line derivative back to the Fréchet derivative on the same owner surface.
    have heq := hdiff.lineDeriv_eq_fderiv (v := H)
    have hline' : lineDeriv ℝ g X H = deriv (fun t : ℝ ↦ g (X + t • H)) 0 := by
      rw [lineDeriv_eq_deriv_directionalSlice]
      rfl
    have h := heq.symm.trans (hline'.trans hline)
    exact h

/-- The Fréchet derivative of the scaled trace-exponential gives its
continuous linear first-order approximation. -/
private theorem hasFDerivAt_trace_exp
    (μ : {μ : ℝ // 0 < μ}) (X : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ)) :
    HasFDerivAt
      (fun Y : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ) ↦
        Matrix.trace (exp ((μ : ℝ)⁻¹ • (Y : Matrix (Fin n) (Fin n) ℝ))))
      (fderiv ℝ
        (fun Y : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ) ↦
          Matrix.trace (exp ((μ : ℝ)⁻¹ • (Y : Matrix (Fin n) (Fin n) ℝ)))) X)
      X := by
  -- Repackage the existing differentiability result as the precise Fréchet derivative theorem.
  exact (fderiv_trace_exp_spec μ X).1.hasFDerivAt

/-- The trace of the exponential of a real symmetric matrix is the sum of the exponentials
of its Hermitian eigenvalues, counted with multiplicity. -/
theorem trace_exp_eq_sum_exp_eigenvalues
    (X : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ)) :
    Matrix.trace (exp (X : Matrix (Fin n) (Fin n) ℝ)) =
      ∑ i : Fin n, Real.exp ((mem_iff_isSymm.mp X.property).isHermitian_of_real.eigenvalues i) := by
  simpa using trace_exp_inv_smul (1 : PosReal) X

/-- For a real symmetric matrix in positive dimension, the trace of its exponential is
strictly positive. -/
theorem trace_exp_pos (hn : 0 < n)
    (X : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ)) :
    0 < Matrix.trace (exp (X : Matrix (Fin n) (Fin n) ℝ)) := by
  simpa using trace_exp_inv_smul_pos hn (1 : PosReal) X

/-- On the real symmetric submodule with the Frobenius norm, the trace of the unscaled
matrix exponential is twice continuously differentiable. -/
theorem contDiff_two_trace_exp_unscaled :
    ContDiff ℝ 2 (fun X : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ) ↦
      Matrix.trace (exp (X : Matrix (Fin n) (Fin n) ℝ))) := by
  simpa using (contDiff_two_trace_exp (n := n) (1 : PosReal))

/-- In positive dimension, the trace-exponential argument of the
logarithm never vanishes. -/
private theorem trace_exp_ne_zero
    {n : ℕ} (hn : 0 < n) (X : (selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ))) :
    Matrix.trace (exp (X : Matrix (Fin n) (Fin n) ℝ)) ≠ 0 := by
  -- The positive trace estimate is exactly the nonvanishing branch condition for `Real.log`.
  exact (trace_exp_pos hn X).ne'

namespace Smoothing

/-- The unscaled potential is the logarithm of the sum of the exponentials of the
Hermitian eigenvalues, counted with multiplicity. -/
theorem logSumExp_apply
    (X : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ)) :
    entropySmoothing X =
      Real.log (∑ i : Fin n, Real.exp ((mem_iff_isSymm.mp X.property).isHermitian_of_real.eigenvalues i)) := by
  rw [entropySmoothing, _root_.logSumExp_apply]

/-- On the symmetric view of a real Hermitian matrix, the unscaled smoothing is the logarithm
of the sum of the exponentials of its ordered eigenvalues. -/
theorem logSumExp_ofHermitian
    (X : {X : Matrix (Fin n) (Fin n) ℝ // X.IsHermitian}) :
    entropySmoothing (ofHermitian X) =
      Real.log (∑ i : Fin n, Real.exp (X.2.eigenvalues i)) := by
  rw [logSumExp_apply, eigenvalues_ofHermitian X]

/-- In dimension `0`, the entropy smoothing is the constant zero
map. -/
theorem logSumExp_eq_zero_dim :
    (entropySmoothing (n := 0)) = fun _ ↦ (0 : ℝ) := by
  -- In dimension `0`, the spectral sum is empty, so `logSumExp` reduces to `Real.log 0 = 0`.
  funext X
  simp [entropySmoothing, logSumExp]

/-- The spectral log-sum-exp of a real symmetric matrix lies between its largest real
spectral value and that value plus μ log n, also in dimension zero. -/
theorem bounds
    (μ : {μ : ℝ // 0 < μ}) (X : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ)) :
    Matrix.greatestEigenvalue (X : Matrix (Fin n) (Fin n) ℝ) ≤ logSumExpMaxEigenvalueSmoothing μ X ∧
      logSumExpMaxEigenvalueSmoothing μ X ≤
        Matrix.greatestEigenvalue (X : Matrix (Fin n) (Fin n) ℝ) + (μ : ℝ) * Real.log (n : ℝ) := by
  by_cases hzero : n = 0
  · subst hzero
    -- In the empty-dimensional case, both the spectrum and the smoothing value collapse to `0`.
    have hsmoothing : logSumExpMaxEigenvalueSmoothing μ X = 0 :=
      (logSumExpMaxEigenvalueSmoothing_eq μ X).trans (by simp)
    have hgreatest : Matrix.greatestEigenvalue (X : Matrix (Fin 0) (Fin 0) ℝ) = 0 := by
      simp [Matrix.greatestEigenvalue, spectrum.of_subsingleton, Real.sSup_empty]
    exact ⟨(hgreatest.trans hsmoothing.symm).le, hsmoothing.le.trans (by simp [hgreatest])⟩
  · let hX := (mem_iff_isSymm.mp X.property).isHermitian_of_real
    let e : Fin (Fintype.card (Fin n)) ≃ Fin n := Fintype.equivOfCardEq (Fintype.card_fin _)
    let i00 : Fin (Fintype.card (Fin n)) := ⟨0, by simpa using Nat.pos_iff_ne_zero.mpr hzero⟩
    let imax : Fin n := e i00
    let lambda0 : ℝ := hX.eigenvalues₀ i00
    let s : ℝ := ∑ i : Fin n, Real.exp (hX.eigenvalues i / (μ : ℝ))
    have hs_pos : 0 < s := by
      have hexp_pos : 0 < Real.exp (hX.eigenvalues imax / (μ : ℝ)) := Real.exp_pos _
      refine lt_of_lt_of_le hexp_pos ?_
      simpa [s] using
        (Finset.single_le_sum
          (fun j _ ↦ (Real.exp_pos (hX.eigenvalues j / (μ : ℝ))).le)
          (Finset.mem_univ imax))
    have himax : hX.eigenvalues imax = lambda0 := by
      change hX.eigenvalues₀ (e.symm (e i00)) = hX.eigenvalues₀ i00
      rw [Equiv.symm_apply_apply]
    have hsingle_le : Real.exp (lambda0 / (μ : ℝ)) ≤ s := by
      simpa [s, himax] using
        (Finset.single_le_sum
          (fun j _ ↦ (Real.exp_pos (hX.eigenvalues j / (μ : ℝ))).le)
          (Finset.mem_univ imax))
    have hmax (i : Fin n) : hX.eigenvalues i ≤ lambda0 := by
      change hX.eigenvalues₀ (e.symm i) ≤ hX.eigenvalues₀ i00
      exact hX.eigenvalues₀_antitone (Fin.le_iff_val_le_val.mpr (Nat.zero_le _))
    have hsum_le :
        s ≤ (n : ℝ) * Real.exp (lambda0 / (μ : ℝ)) := by
      calc
        s = ∑ i : Fin n, Real.exp (hX.eigenvalues i / (μ : ℝ)) := rfl
        _ ≤ ∑ _i : Fin n, Real.exp (lambda0 / (μ : ℝ)) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          apply Real.exp_le_exp.mpr
          exact div_le_div_of_nonneg_right (hmax i) μ.2.le
        _ = (n : ℝ) * Real.exp (lambda0 / (μ : ℝ)) := by
          simp [nsmul_eq_mul]
    have hμ_ne : (μ : ℝ) ≠ 0 := ne_of_gt μ.2
    have hlower_log :
        lambda0 / (μ : ℝ) ≤ Real.log s := by
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hsingle_le
    have hupper_log :
        Real.log s ≤ Real.log (n : ℝ) + lambda0 / (μ : ℝ) := by
      have hlog := Real.log_le_log hs_pos hsum_le
      have hn_ne : (n : ℝ) ≠ 0 := by
        exact_mod_cast hzero
      simpa [Real.log_mul hn_ne (Real.exp_ne_zero _), Real.log_exp] using hlog
    have hlower_scaled :
        lambda0 ≤ (μ : ℝ) * Real.log s := by
      have hscaled := mul_le_mul_of_nonneg_left hlower_log μ.2.le
      simpa [s, div_eq_mul_inv, hμ_ne, mul_assoc, mul_left_comm, mul_comm] using hscaled
    have hupper_scaled :
        (μ : ℝ) * Real.log s ≤ lambda0 + (μ : ℝ) * Real.log (n : ℝ) := by
      have hscaled := mul_le_mul_of_nonneg_left hupper_log μ.2.le
      have hrewrite :
          (μ : ℝ) * (Real.log (n : ℝ) + lambda0 / (μ : ℝ)) =
            lambda0 + (μ : ℝ) * Real.log (n : ℝ) := by
        rw [mul_add]
        field_simp [hμ_ne]
        ring
      exact hscaled.trans_eq hrewrite
    have hsmoothing : logSumExpMaxEigenvalueSmoothing μ X = (μ : ℝ) * Real.log s :=
      logSumExpMaxEigenvalueSmoothing_eq μ X
    have hgreatest :
        Matrix.greatestEigenvalue (X : Matrix (Fin n) (Fin n) ℝ) = lambda0 :=
      hX.greatestEigenvalue_eq_eigenvalues₀ i00.isLt
    constructor
    · -- The largest eigenvalue is controlled by the logarithm of the sum through the largest term.
      calc
        Matrix.greatestEigenvalue (X : Matrix (Fin n) (Fin n) ℝ) = lambda0 := hgreatest
        _ ≤ (μ : ℝ) * Real.log s := hlower_scaled
        _ = logSumExpMaxEigenvalueSmoothing μ X := hsmoothing.symm
    · -- The whole sum is at most `n` copies of the largest exponential term.
      calc
        logSumExpMaxEigenvalueSmoothing μ X = (μ : ℝ) * Real.log s := hsmoothing
        _ ≤ lambda0 + (μ : ℝ) * Real.log (n : ℝ) := hupper_scaled
        _ = _ := congrArg (fun t : ℝ ↦ t + (μ : ℝ) * Real.log (n : ℝ)) hgreatest.symm

/-- The spectral smoothing function is Y ↦ μ log (Trace (exp (Y / μ))). -/
private theorem eq_log_trace_exp_fun
    (μ : {μ : ℝ // 0 < μ}) :
    (logSumExpMaxEigenvalueSmoothing μ : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ) → ℝ) =
      fun Y : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ) ↦
        (μ : ℝ) * Real.log
          (Matrix.trace (exp ((μ : ℝ)⁻¹ • (Y : Matrix (Fin n) (Fin n) ℝ)))) := by
  funext Y
  exact (logSumExpMaxEigenvalueSmoothing_eq μ Y).trans
    (congrArg (fun t : ℝ ↦ (μ : ℝ) * Real.log t) (trace_exp_inv_smul μ Y).symm)

/-- The logarithmic chain-rule functional evaluated on H is the Frobenius
pairing of the normalized exponential with H. -/
private theorem chain_deriv_apply
    (μ : {μ : ℝ // 0 < μ}) (X : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ)) :
    ∀ H : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ),
      ((((μ : ℝ) * (Matrix.trace (exp ((μ : ℝ)⁻¹ • (X : Matrix (Fin n) (Fin n) ℝ))))⁻¹) •
          fderiv ℝ
            (fun Y : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ) ↦
              Matrix.trace (exp ((μ : ℝ)⁻¹ • (Y : Matrix (Fin n) (Fin n) ℝ)))) X) H) =
        ⟪expGradient μ X, H⟫_F := by
  have hμ_ne : (μ : ℝ) ≠ 0 := ne_of_gt μ.2
  intro H
  -- Evaluate the continuous linear functional on `H` and simplify the scalar prefactor first.
  rw [_root_.smul_apply]
  rw [(fderiv_trace_exp_spec μ X).2 H]
  calc
    ((μ : ℝ) * (Matrix.trace (exp ((μ : ℝ)⁻¹ • (X : Matrix (Fin n) (Fin n) ℝ))))⁻¹) *
        (((μ : ℝ)⁻¹) * Matrix.trace ((H : Matrix (Fin n) (Fin n) ℝ) * exp ((μ : ℝ)⁻¹ • (X : Matrix (Fin n) (Fin n) ℝ))))
      =
        (Matrix.trace (exp ((μ : ℝ)⁻¹ • (X : Matrix (Fin n) (Fin n) ℝ))))⁻¹ *
          Matrix.trace ((H : Matrix (Fin n) (Fin n) ℝ) * exp ((μ : ℝ)⁻¹ • (X : Matrix (Fin n) (Fin n) ℝ))) := by
            field_simp [hμ_ne]
    _ =
        Matrix.trace
          ((H : Matrix (Fin n) (Fin n) ℝ) *
            ((Matrix.trace (exp ((μ : ℝ)⁻¹ • (X : Matrix (Fin n) (Fin n) ℝ))))⁻¹ •
              exp ((μ : ℝ)⁻¹ • (X : Matrix (Fin n) (Fin n) ℝ)))) := by
            rw [Matrix.mul_smul, Matrix.trace_smul]
            simp [smul_eq_mul]
    _ = Matrix.trace ((H : Matrix (Fin n) (Fin n) ℝ) * (expGradient μ X : Matrix (Fin n) (Fin n) ℝ)) := by
          rw [coe_expGradient]
    _ = ⟪expGradient μ X, H⟫_F := by
          rw [frobeniusInner_eq_trace_mul]

/-- In positive dimension, the logarithmic trace-exponential has Fréchet derivative
μ / Trace (exp (X / μ)) times the derivative of the scaled trace-exponential. -/
private theorem hasFDerivAt_log_trace_exp
    (hn : 0 < n) (μ : {μ : ℝ // 0 < μ})
    (X : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ)) :
    HasFDerivAt
      (fun Y : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ) ↦
        (μ : ℝ) * Real.log
          (Matrix.trace (exp ((μ : ℝ)⁻¹ • (Y : Matrix (Fin n) (Fin n) ℝ)))))
      ((((μ : ℝ) * (Matrix.trace (exp ((μ : ℝ)⁻¹ • (X : Matrix (Fin n) (Fin n) ℝ))))⁻¹) •
          fderiv ℝ
            (fun Y : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ) ↦
              Matrix.trace (exp ((μ : ℝ)⁻¹ • (Y : Matrix (Fin n) (Fin n) ℝ)))) X) :
        StrongDual ℝ (selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ)))
      X := by
  let g : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ) → ℝ := fun Y ↦
    Matrix.trace (exp ((μ : ℝ)⁻¹ • (Y : Matrix (Fin n) (Fin n) ℝ)))
  have hcore : HasFDerivAt g (fderiv ℝ g X) X := by
    -- Reuse the packaged Fréchet derivative of the trace-exponential core.
    simpa [g] using (hasFDerivAt_trace_exp (n := n) μ X)
  have hpos : 0 < g X := by
    -- Positive dimension keeps the logarithm on its positive branch.
    simpa [g] using trace_exp_inv_smul_pos (n := n) hn μ X
  have hlog := hcore.log hpos.ne'
  -- The remaining scalar factor is the fixed smoothing parameter.
  simpa [g, smul_smul, mul_assoc, mul_left_comm, mul_comm] using!
    hlog.const_mul (μ : ℝ)

/-- In dimension zero, the spectral smoothing function is identically zero. -/
theorem eq_zero_dim
    (μ : {μ : ℝ // 0 < μ}) :
    logSumExpMaxEigenvalueSmoothing (n := 0) μ =
      fun _ : selfAdjointMatricesSubmodule (1 : Matrix (Fin 0) (Fin 0) ℝ) ↦ (0 : ℝ) := by
  funext Y
  simp [logSumExpMaxEigenvalueSmoothing]

/-- For positive μ, the spectral log-sum-exp is Fréchet differentiable at every
real symmetric X. Its derivative in direction H is the Frobenius pairing
of the normalized exponential of X / μ with H. -/
theorem fderiv_eq_inner
    (μ : {μ : ℝ // 0 < μ}) (X : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ)) :
    DifferentiableAt ℝ (logSumExpMaxEigenvalueSmoothing μ) X ∧
      ∀ H : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ),
        fderiv ℝ (logSumExpMaxEigenvalueSmoothing μ) X H =
          ⟪expGradient μ X, H⟫_F := by
  by_cases hzero : n = 0
  · subst hzero
    constructor
    · -- In dimension `0`, the smoothing owner is the constant zero map.
      rw [eq_zero_dim (μ := μ)]
      simp
    · intro H
      -- The Fréchet derivative of a constant map and the Frobenius pairing on `𝕊^0` both vanish.
      rw [eq_zero_dim (μ := μ)]
      have hX : X = 0 := Subsingleton.elim _ _
      have hH : H = 0 := Subsingleton.elim _ _
      subst hX
      subst hH
      rw [RealSymmetricMatrixSpace.frobeniusInner_def]
      simp
  · have hn : 0 < n := Nat.pos_iff_ne_zero.mpr hzero
    have hderiv_trace :
        HasFDerivAt
          (logSumExpMaxEigenvalueSmoothing μ)
          ((((μ : ℝ) * (Matrix.trace (exp ((μ : ℝ)⁻¹ • (X : Matrix (Fin n) (Fin n) ℝ))))⁻¹) •
              fderiv ℝ
                (fun Y : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ) ↦
                  Matrix.trace (exp ((μ : ℝ)⁻¹ • (Y : Matrix (Fin n) (Fin n) ℝ)))) X) :
            StrongDual ℝ (selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ)))
          X := by
      -- Rewrite the smoothing owner into the stable trace/log presentation before using the
      -- already-packaged positive-branch derivative theorem.
      simpa [eq_log_trace_exp_fun (n := n) μ] using
        (hasFDerivAt_log_trace_exp (n := n) hn μ X)
    constructor
    · -- The Fréchet derivative certifies differentiability.
      exact ⟨_, hderiv_trace⟩
    · intro H
      -- Evaluate the Fréchet derivative and then rewrite it into the Frobenius pairing formula.
      have derivative_eq {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
          {f : E → ℝ} {x : E} {f' : E →L[ℝ] ℝ} (h : HasFDerivAt f f' x) :
          fderiv ℝ f x = f' := h.fderiv
      rw [derivative_eq hderiv_trace]
      exact chain_deriv_apply (n := n) μ X H

/-- For positive μ, the spectral log-sum-exp is Fréchet differentiable on the
real symmetric submodule. Its derivative on H is the trace of H times the
normalized exponential of X / μ. -/
theorem fderiv_eq_trace
    (μ : {μ : ℝ // 0 < μ}) (X : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ)) :
    DifferentiableAt ℝ (logSumExpMaxEigenvalueSmoothing μ) X ∧
      ∀ H : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ),
        fderiv ℝ (logSumExpMaxEigenvalueSmoothing μ) X H =
          Matrix.trace ((H : Matrix (Fin n) (Fin n) ℝ) * (expGradient μ X : Matrix (Fin n) (Fin n) ℝ)) := by
  rcases fderiv_eq_inner μ X with ⟨hdiff, hderiv⟩
  constructor
  · exact hdiff
  · intro H
    -- Rewrite the intrinsic Frobenius pairing into the ambient trace formula from the textbook.
    rw [hderiv H, frobeniusInner_eq_trace_mul]

end Smoothing

end RealSymmetricMatrixSpace

/-- `entropySmoothing` agrees with the trace-exponential
formula `log (Trace (exp X))`. -/
theorem entropySmoothing_eq_log_trace_exp
    (X : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ)) :
    entropySmoothing X = Real.log (Matrix.trace (exp (X : (Matrix (Fin n) (Fin n) ℝ)))) := by
  -- Replace the eigenvalue sum by the canonical trace of the matrix exponential.
  rw [RealSymmetricMatrixSpace.Smoothing.logSumExp_apply,
    RealSymmetricMatrixSpace.trace_exp_eq_sum_exp_eigenvalues]

/-- As functions on the real symmetric submodule, the unscaled potential equals
the logarithm of the trace of the matrix exponential. -/
theorem RealSymmetricMatrixSpace.Smoothing.logSumExp_eq_log_trace_exp_fun
    {n : ℕ} :
    (entropySmoothing (n := n)) =
      fun X : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ) ↦
        Real.log (Matrix.trace (exp (X : Matrix (Fin n) (Fin n) ℝ))) := by
  -- Package the pointwise rewrite as a function equality so later smoothness/derivative steps
  -- can work on a single target surface.
  funext X
  exact entropySmoothing_eq_log_trace_exp X

/-- In positive dimension, the unscaled potential is twice continuously differentiable
on the real symmetric submodule with its Frobenius norm. -/
theorem RealSymmetricMatrixSpace.Smoothing.contDiff_two_logSumExp_of_pos
    {n : ℕ} (hn : 0 < n) :
    ContDiff ℝ 2 (entropySmoothing (n := n)) := by
  -- Rewrite to the trace-exponential surface so the only remaining work is the `Real.log`
  -- chain rule on a positive argument.
  rw [RealSymmetricMatrixSpace.Smoothing.logSumExp_eq_log_trace_exp_fun]
  refine ContDiff.log RealSymmetricMatrixSpace.contDiff_two_trace_exp_unscaled ?_
  intro X
  exact RealSymmetricMatrixSpace.trace_exp_ne_zero hn X

end
