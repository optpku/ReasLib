/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.InverseProblems.ExpectedEstimationError
public import ReasLib.Analysis.InverseProblems.Nullspace
public import ReasLib.Analysis.InverseProblems.NoiseAmplification
public import ReasLib.Analysis.InverseProblems.SpectralRepresentation
public import ReasLib.Probability.Moments.WhiteNoise
import ReasLib.Analysis.Matrix.EuclideanAction
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Spectral formulas for expected estimation error

Under semidiscrete white noise and matching spectral factorizations of the
forward and reconstruction matrices, the expected squared error splits into
three terms. The squared bias on the kernel-orthogonal component uses the
squared filter complement, the squared norm of the nullspace component
accounts for the undetectable part of the truth, and the noise variance
multiplies the sum of squared filter weights divided by squared singular
values. The filter vanishes at zero, so the formulas include zero singular
values using total division.

## References

* Curtis R. Vogel, *Computational Methods for Inverse Problems*, Chapter 7.
-/

public section

noncomputable section

open scoped BigOperators Matrix

namespace FilterRegularization

universe u v w

variable {Ω : Type u} [MeasurableSpace Ω]
variable {n : Type v} [Fintype n] [DecidableEq n]
variable {μ : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure μ]
variable {K U V Rα : Matrix n n ℝ} {wα : ℝ → ℝ} {s : n → ℝ}
variable {fTrue : EuclideanSpace ℝ n} {η : Ω → EuclideanSpace ℝ n} {σ : ℝ}

/-- Under the semidiscrete white-noise model on the data coordinates, the expected squared norm
after applying a rectangular reconstruction matrix is the noise variance scale `σ ^ 2` times
the reconstruction operator's noise-amplification trace. -/
theorem integral_sqNorm_eq_noiseAmplification
    {m : Type w} [Fintype m] [DecidableEq m]
    (hη : HasSemidiscreteWhiteNoiseModel μ η σ) (B : Matrix m n ℝ) :
    ∫ ω, ‖B.toEuclideanLin (η ω)‖ ^ 2 ∂μ =
      σ ^ 2 * noiseAmplificationTrace B.toEuclideanLin.toContinuousLinearMap := by
  have hLinearEq :
      (fun ω ↦ B.toEuclideanLin (η ω)) = ProbabilityTheory.linearEstimator B η := by
    funext ω
    rw [ProbabilityTheory.linearEstimator_apply]
  have hNoiseLp : MeasureTheory.MemLp (fun ω ↦ B.toEuclideanLin (η ω)) 2 μ :=
    hη.memLp.continuousLinearMap_comp B.toEuclideanLin.toContinuousLinearMap
  rw [ProbabilityTheory.expected_sqNorm_eq_trace_secondMomentMatrix hNoiseLp, hLinearEq,
    ProbabilityTheory.MinimumVarianceLinear.secondMomentMatrix_linearEstimator hη.memLp B,
    hη.secondMoment_eq, noiseAmplificationTrace_toEuclideanLin_eq_trace]
  simp only [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  rw [Matrix.trace_mul_comm B Bᵀ]

omit [MeasurableSpace Ω] in
/-- Pointwise squared estimation error splits into the squared norm of projected bias plus
propagated noise, and the squared norm of the orthogonal kernel component. -/
private lemma estimationError_normSq_eq_projectedBiasNoise_add_nullspaceNormSq
    (hK : K = U * Matrix.diagonal s * Vᵀ)
    (hRα : HasReconstructionSpectralRep Rα U V wα s)
    (ω : Ω) :
    ‖estimationError Rα.toEuclideanLin.toContinuousLinearMap
        K.toEuclideanLin.toContinuousLinearMap fTrue (η ω)‖ ^ 2 =
      ‖(Rα.toEuclideanLin (K.toEuclideanLin fTrue) -
          (fTrue -
            nullspaceComponent K.toEuclideanLin.toContinuousLinearMap
              fTrue)) +
        Rα.toEuclideanLin (η ω)‖ ^ 2 +
        ‖nullspaceComponent K.toEuclideanLin.toContinuousLinearMap fTrue‖ ^ 2 := by
  let Kclm : (EuclideanSpace ℝ n) →L[ℝ] EuclideanSpace ℝ n :=
    K.toEuclideanLin.toContinuousLinearMap
  let floor : EuclideanSpace ℝ n := nullspaceComponent Kclm fTrue
  let proj : EuclideanSpace ℝ n := fTrue - floor
  let bias : EuclideanSpace ℝ n := Rα.toEuclideanLin (K.toEuclideanLin fTrue) - proj
  let propagatedNoise : EuclideanSpace ℝ n := Rα.toEuclideanLin (η ω)
  have hError :
      estimationError Rα.toEuclideanLin.toContinuousLinearMap
          K.toEuclideanLin.toContinuousLinearMap fTrue (η ω) =
        (bias + propagatedNoise) - floor := by
    -- Expand the error and regroup the deterministic projected component and the nullspace floor.
    rw [estimationError_def, map_add]
    change Rα.toEuclideanLin (K.toEuclideanLin fTrue) + propagatedNoise - fTrue =
      Rα.toEuclideanLin (K.toEuclideanLin fTrue) - (fTrue - floor) + propagatedNoise - floor
    abel
  have hFloorMem : floor ∈ Kclm.ker := by
    -- The nullspace floor is exactly the `ker K` projection.
    simpa [floor] using nullspaceComponent_mem_ker Kclm fTrue
  have hProjMem : proj ∈ Kclm.kerᗮ := by
    -- The complementary projected component lies in `ker Kᗮ`.
    simpa [proj, floor] using sub_nullspaceComponent_mem_kerOrthogonal Kclm fTrue
  have hReconMem :
      Rα.toEuclideanLin (K.toEuclideanLin fTrue) ∈ Kclm.kerᗮ := by
    -- Every reconstruction output belongs to the orthogonal complement of `ker K`.
    simpa [Kclm] using
      hRα.toEuclideanLin_mem_kerOrthogonal hK (K.toEuclideanLin fTrue)
  have hNoiseMem : propagatedNoise ∈ Kclm.kerᗮ := by
    -- The propagated noise is another reconstruction output, so it has the same orthogonality.
    simpa [propagatedNoise, Kclm] using
      hRα.toEuclideanLin_mem_kerOrthogonal hK (η ω)
  have hBiasMem : bias ∈ Kclm.kerᗮ := by
    -- Subtract the projected component inside the same orthogonal complement.
    exact Kclm.kerᗮ.sub_mem hReconMem hProjMem
  have hSumMem : bias + propagatedNoise ∈ Kclm.kerᗮ := by
    -- The full non-nullspace component stays inside `ker Kᗮ`.
    exact Kclm.kerᗮ.add_mem hBiasMem hNoiseMem
  have hInner :
      inner ℝ (bias + propagatedNoise) (-floor) = 0 := by
    exact Submodule.inner_left_of_mem_orthogonal (Kclm.ker.neg_mem hFloorMem) hSumMem
  -- Rewrite the error into an orthogonal sum and apply the Pythagorean identity.
  rw [hError, sub_eq_add_neg]
  simpa [pow_two, floor] using
    norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero
      (bias + propagatedNoise) (-floor) hInner

/-- On the kernel-orthogonal component of a vector, the reconstruction bias acts diagonally
in the right singular coordinates with weights `wα (s i ^ 2) - 1`. -/
private lemma reconstructionOnProjectedComponent_eq_orthogonalDiagonalDeviation
    (hK : K = U * Matrix.diagonal s * Vᵀ)
    (hRα : HasReconstructionSpectralRep Rα U V wα s)
    (x : EuclideanSpace ℝ n) :
    Rα.toEuclideanLin
        (K.toEuclideanLin
          (x -
            nullspaceComponent K.toEuclideanLin.toContinuousLinearMap
              x)) -
      (x -
        nullspaceComponent K.toEuclideanLin.toContinuousLinearMap
          x) =
      V.toEuclideanLin
        ((Matrix.diagonal (fun i ↦ wα (s i ^ 2) - 1)).toEuclideanLin
          ((Vᵀ).toEuclideanLin
            (x -
              nullspaceComponent K.toEuclideanLin.toContinuousLinearMap
                x))) := by
  let proj := x - nullspaceComponent K.toEuclideanLin.toContinuousLinearMap x
  let ξ := Vᵀ.toEuclideanLin proj
  change Rα.toEuclideanLin (K.toEuclideanLin proj) - proj =
    V.toEuclideanLin ((Matrix.diagonal (fun i ↦ wα (s i ^ 2) - 1)).toEuclideanLin ξ)
  let D := Matrix.diagonal (fun i ↦ wα (s i ^ 2))
  have hApply : Rα.toEuclideanLin (K.toEuclideanLin proj) =
      V.toEuclideanLin (D.toEuclideanLin ξ) := by
    rw [Matrix.toEuclideanLin_mul_apply Rα K, hRα.mul_forward_eq hK]
    rw [← Matrix.toEuclideanLin_mul_apply (V * D) Vᵀ, ← Matrix.toEuclideanLin_mul_apply V D]
  have hProj : V.toEuclideanLin ξ = proj :=
    Matrix.toEuclideanLin_apply_transpose_of_orthogonal V hRα.orthogonalV proj
  have hDiagonal : Matrix.diagonal (fun i ↦ wα (s i ^ 2) - 1) = D - 1 := by
    dsimp [D]
    rw [← Matrix.diagonal_one, ← Matrix.diagonal_sub]
  have hDeviation : (D - 1).toEuclideanLin ξ = D.toEuclideanLin ξ - ξ := by
    rw [map_sub]
    change D.toEuclideanLin ξ - Matrix.toLpLin 2 2 (1 : Matrix n n ℝ) ξ = _
    rw [Matrix.toLpLin_one, LinearMap.id_apply]
  rw [hApply, hDiagonal, hDeviation, map_sub, hProj]

/-- For a forward matrix and reconstruction with matching spectral factorizations, the expected
squared error under semidiscrete white noise is the squared projected bias plus the squared kernel
component of the truth and the noise variance scale times the reconstruction's noise-amplification
trace. -/
theorem expectedSqEstimationError_eq_projectedBias_add_noiseAmplification
    (hη : HasSemidiscreteWhiteNoiseModel μ η σ)
    (hK : K = U * Matrix.diagonal s * Vᵀ)
    (hRα : HasReconstructionSpectralRep Rα U V wα s) :
    expectedSqEstimationError μ Rα.toEuclideanLin.toContinuousLinearMap
        K.toEuclideanLin.toContinuousLinearMap fTrue η =
      ‖Rα.toEuclideanLin (K.toEuclideanLin fTrue) -
          (fTrue -
            nullspaceComponent K.toEuclideanLin.toContinuousLinearMap
              fTrue)‖ ^ 2 +
        ‖nullspaceComponent K.toEuclideanLin.toContinuousLinearMap fTrue‖ ^ 2 +
        σ ^ 2 * noiseAmplificationTrace Rα.toEuclideanLin.toContinuousLinearMap := by
  let floor : EuclideanSpace ℝ n :=
    nullspaceComponent K.toEuclideanLin.toContinuousLinearMap fTrue
  let bias : EuclideanSpace ℝ n :=
    Rα.toEuclideanLin (K.toEuclideanLin fTrue) - (fTrue - floor)
  let noise : Ω → EuclideanSpace ℝ n := fun ω ↦ Rα.toEuclideanLin (η ω)
  let cross : Ω → ℝ := fun ω ↦ 2 * inner ℝ bias (noise ω)
  let variance : Ω → ℝ := fun ω ↦ ‖noise ω‖ ^ 2
  let constBias : Ω → ℝ := fun _ ↦ ‖bias‖ ^ 2 + ‖floor‖ ^ 2
  have h_two_le : (1 : ENNReal) ≤ 2 := by
    norm_num
  have hNoiseLp : MeasureTheory.MemLp noise 2 μ := by
    -- The propagated noise is a fixed continuous linear image of the white-noise field.
    simpa [noise] using
      hη.memLp.continuousLinearMap_comp Rα.toEuclideanLin.toContinuousLinearMap
  have hNoiseInt : MeasureTheory.Integrable noise μ := hNoiseLp.integrable h_two_le
  have hNoiseSqInt : MeasureTheory.Integrable (fun ω ↦ ‖noise ω‖ ^ 2) μ := by
    exact MeasureTheory.MemLp.integrable_norm_pow (p := 2) hNoiseLp (by decide)
  have hCrossInt : MeasureTheory.Integrable cross μ := by
    -- The mixed term is a constant multiple of the integrable scalar pairing with the noise.
    simpa [cross] using (hNoiseInt.const_inner bias).const_mul (2 : ℝ)
  have hVarianceInt : MeasureTheory.Integrable variance μ := by
    -- The variance term is exactly the squared-norm integrand of the propagated noise.
    simpa [variance] using hNoiseSqInt
  have hConstBiasInt : MeasureTheory.Integrable constBias μ :=
    MeasureTheory.integrable_const _
  have hPointwise :
      (fun ω ↦ ‖estimationError Rα.toEuclideanLin.toContinuousLinearMap
          K.toEuclideanLin.toContinuousLinearMap fTrue (η ω)‖ ^ 2) =
        fun ω ↦ constBias ω + cross ω + variance ω := by
    -- Expand the squared norm after separating the kernel component.
    funext ω
    rw [estimationError_normSq_eq_projectedBiasNoise_add_nullspaceNormSq
      (K := K) (U := U) (V := V) (Rα := Rα) (wα := wα) (s := s)
      (fTrue := fTrue) (η := η) hK hRα ω]
    rw [norm_add_sq_real]
    dsimp [constBias, cross, variance, noise, bias, floor]
    ring
  have hAssoc :
      (fun ω ↦ constBias ω + cross ω + variance ω) =
        fun ω ↦ constBias ω + (cross ω + variance ω) := by
    funext ω
    ring
  have hSplit :
      ∫ ω, constBias ω + (cross ω + variance ω) ∂μ =
        ∫ ω, constBias ω ∂μ + ∫ ω, cross ω + variance ω ∂μ := by
    simpa using
      (MeasureTheory.integral_add hConstBiasInt (hCrossInt.add hVarianceInt))
  have hCrossVarianceSplit :
      ∫ ω, cross ω + variance ω ∂μ = ∫ ω, cross ω ∂μ + ∫ ω, variance ω ∂μ := by
    simpa using
      (MeasureTheory.integral_add (μ := μ) (f := cross) (g := variance) hCrossInt hVarianceInt)
  have hCrossZero : ∫ ω, cross ω ∂μ = 0 := by
    -- The white-noise mean-zero hypothesis removes the mixed term.
    change (∫ ω, 2 * inner ℝ bias (Rα.toEuclideanLin (η ω)) ∂μ) = 0
    rw [MeasureTheory.integral_const_mul, hη.integral_inner_matrix_eq_zero bias Rα,
      mul_zero]
  have hVariance :
      ∫ ω, variance ω ∂μ =
        σ ^ 2 * noiseAmplificationTrace Rα.toEuclideanLin.toContinuousLinearMap := by
    -- The remaining quadratic noise term is exactly the noise-amplification trace term.
    rw [show variance = fun ω ↦ ‖noise ω‖ ^ 2 by
      funext ω
      simp [variance]]
    rw [integral_sqNorm_eq_noiseAmplification
      (μ := μ) (η := η) (σ := σ) hη Rα]
  have hConstBias : (∫ ω, constBias ω ∂μ) = ‖bias‖ ^ 2 + ‖floor‖ ^ 2 := by
    simp [constBias]
  rw [expectedSqEstimationError_def, hPointwise, hAssoc, hSplit, hCrossVarianceSplit, hCrossZero,
    hVariance, hConstBias]
  simp [bias, floor]

/-- For matching forward and reconstruction spectral factorizations, the squared projected bias
is the sum over the right singular coordinates of the truth's kernel-orthogonal component, with
each squared coordinate weighted by the squared filter complement. -/
theorem projectedBias_sq_eq_spectralSum
    (hK : K = U * Matrix.diagonal s * Vᵀ)
    (hRα : HasReconstructionSpectralRep Rα U V wα s) :
    ‖Rα.toEuclideanLin (K.toEuclideanLin fTrue) -
        (fTrue -
          nullspaceComponent K.toEuclideanLin.toContinuousLinearMap
            fTrue)‖ ^ 2 =
      ∑ i : n,
          (1 - wα (s i ^ 2)) ^ 2 *
            (((Vᵀ).toEuclideanLin
                (fTrue -
                  nullspaceComponent K.toEuclideanLin.toContinuousLinearMap
                    fTrue)) i) ^ 2 := by
  let floor : EuclideanSpace ℝ n :=
    nullspaceComponent K.toEuclideanLin.toContinuousLinearMap fTrue
  let proj : EuclideanSpace ℝ n := fTrue - floor
  let ξ : EuclideanSpace ℝ n := (Vᵀ).toEuclideanLin proj
  let d : n → ℝ := fun i ↦ wα (s i ^ 2) - 1
  have hForward :
      K.toEuclideanLin proj = K.toEuclideanLin fTrue := by
    -- Replace `fTrue` by its projected component before moving to spectral coordinates.
    simpa [proj, floor] using
      map_sub_nullspaceComponent K.toEuclideanLin.toContinuousLinearMap fTrue
  have hBias :
      Rα.toEuclideanLin (K.toEuclideanLin fTrue) - proj =
        V.toEuclideanLin ((Matrix.diagonal d).toEuclideanLin ξ) := by
    rw [← hForward]
    simpa [floor, proj, ξ, d] using
      reconstructionOnProjectedComponent_eq_orthogonalDiagonalDeviation
        (K := K) (U := U) (V := V) (Rα := Rα) (wα := wα) (s := s)
        hK hRα fTrue
  have hDiagNorm :
      ‖V.toEuclideanLin ((Matrix.diagonal d).toEuclideanLin ξ)‖ ^ 2 =
        ‖(Matrix.diagonal d).toEuclideanLin ξ‖ ^ 2 := by
    -- Orthogonal changes of basis preserve Euclidean norm.
    rw [Matrix.toEuclideanLin_norm_sq_eq_of_orthogonal V hRα.orthogonalV
      ((Matrix.diagonal d).toEuclideanLin ξ)]
  have hSign :
      ∑ i : n, (d i) ^ 2 * (ξ i) ^ 2 =
        ∑ i : n, (1 - wα (s i ^ 2)) ^ 2 * (ξ i) ^ 2 := by
    -- Squaring removes the sign change between `wα - 1` and `1 - wα`.
    refine Finset.sum_congr rfl ?_
    intro i _
    dsimp [d]
    ring
  -- Normalize the bias to the orthogonal-diagonal form, drop the orthogonal factor, and read
  -- the remaining diagonal operator coordinatewise.
  rw [hBias, hDiagNorm, Matrix.toEuclideanLin_diagonal_norm_sq, hSign]

/-- For a reconstruction with the spectral filter representation, its noise-amplification trace
is the sum of squared filter weights divided by squared singular values, with zero singular values
handled by total division and the condition `wα 0 = 0`. -/
theorem noiseAmplificationTrace_eq_spectralSum
    (hRα : HasReconstructionSpectralRep Rα U V wα s) :
    noiseAmplificationTrace Rα.toEuclideanLin.toContinuousLinearMap =
      ∑ i : n, (wα (s i ^ 2)) ^ 2 / (s i ^ 2) := by
  rw [noiseAmplificationTrace_toEuclideanLin_eq_trace]
  exact HasReconstructionSpectralRep.trace_transpose_mul_eq_sum hRα

/-- For matching forward and reconstruction spectral factorizations and semidiscrete white noise,
the expected squared error is the spectral bias on the kernel-orthogonal component of the truth,
plus the squared kernel component and the spectral noise variance. The filter condition
`wα 0 = 0` allows zero singular values. -/
theorem expectedSqEstimationError_eq_spectralSum
    (hη : HasSemidiscreteWhiteNoiseModel μ η σ)
    (hK : K = U * Matrix.diagonal s * Vᵀ)
    (hRα : HasReconstructionSpectralRep Rα U V wα s) :
    expectedSqEstimationError μ Rα.toEuclideanLin.toContinuousLinearMap
        K.toEuclideanLin.toContinuousLinearMap fTrue η =
      (∑ i : n,
          (1 - wα (s i ^ 2)) ^ 2 *
            (((Vᵀ).toEuclideanLin
                (fTrue -
                  nullspaceComponent K.toEuclideanLin.toContinuousLinearMap
                    fTrue)) i) ^ 2) +
        ‖nullspaceComponent K.toEuclideanLin.toContinuousLinearMap fTrue‖ ^ 2 +
        σ ^ 2 * (∑ i : n, (wα (s i ^ 2)) ^ 2 / (s i ^ 2)) := by
  -- Assemble the full spectral formula by rewriting the bias and variance terms separately.
  rw [expectedSqEstimationError_eq_projectedBias_add_noiseAmplification
    (μ := μ) (K := K) (U := U) (V := V) (Rα := Rα) (wα := wα) (s := s)
    (fTrue := fTrue) (η := η) (σ := σ) hη hK hRα]
  rw [projectedBias_sq_eq_spectralSum
    (K := K) (U := U) (V := V) (Rα := Rα) (wα := wα) (s := s)
    (fTrue := fTrue) hK hRα]
  rw [noiseAmplificationTrace_eq_spectralSum
    (Rα := Rα) (U := U) (V := V) (wα := wα) (s := s) hRα]

end FilterRegularization
