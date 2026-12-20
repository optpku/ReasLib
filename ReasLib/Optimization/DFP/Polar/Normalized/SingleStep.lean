/-
Copyright (c) 2026 Zichen Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, Zichen Wang, ReasBook
Integration reference: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Analytic.Sinc
public import ReasLib.Optimization.DFP.InverseUpdate.FactoredHessian
public import ReasLib.Optimization.DFP.Polar.Normalized.AngularScale
public import ReasLib.Optimization.DFP.Polar.StageFeasibility

/-!
# Linear-scale polar DFP stages

Sinc regularization extends the polar DFP stage at angle `a * τ` to zero
scale. At positive scale the normalized stage is an exact diagonal congruence
of the raw update, and its fixed-input limit holds for arbitrary convergent
multiplier paths.
-/

public section

noncomputable section

open Filter
open scoped Matrix Topology

namespace DFP.Polar.Normalized

open StageFeasibility (stateMatrix stateMatrix_def continuous_stateMatrix)
open DFP.InverseUpdate (factoredHessianStep factoredHessianStep_def
  factoredHessianStep_congr_symm)

/-- The linear normalization matrix `diag(τ, 1)`. -/
@[expose] def linearScaleMatrix (τ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal ![τ, 1]

/-- The inverse linear scale `diag(τ⁻¹, 1)`, with totalized inverse at zero. -/
@[expose] def linearInvScaleMatrix (τ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal ![τ⁻¹, 1]

/-- Undoing the linear scaling is congruence by the inverse scale matrix. -/
theorem rawMatrix_eq_congruence (x : ℝ × ℝ × ℝ) (τ : ℝ) :
    AngularScale.rawMatrix τ x = linearInvScaleMatrix τ * stateMatrix x * linearInvScaleMatrix τ := by
  ext i j
  fin_cases i
  all_goals fin_cases j
  all_goals simp only [AngularScale.rawMatrix, stateMatrix_def, RealSymmetric2.matrix_eq, linearInvScaleMatrix,
    Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.of_apply, Fin.zero_eta, Fin.mk_one,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, div_eq_mul_inv, ← inv_pow]
  all_goals ring

/-- The canceled sine factor for the linear angle `a * τ`. -/
private def linearSinFactor (a τ : ℝ) : ℝ :=
  a * Real.sinc (a * τ)

/-- The canceled cotangent factor for the linear angle `a * τ`. -/
private def linearCotFactor (a τ : ℝ) : ℝ :=
  Real.cos (a * τ) / linearSinFactor a τ

/-- The gradient-change vector in the linear scale chart. -/
private def linearStepW (a τ : ℝ) (x : ℝ × ℝ × ℝ) (ζ η : ℝ) : Fin 2 → ℝ :=
  ![(η - ζ) * linearCotFactor a τ - ζ * τ ^ 2 * slope x, η]

/-- The displacement and gradient-change pairing in the linear scale chart. -/
def linearStageSigma (a τ : ℝ) (x : ℝ × ℝ × ℝ) (ζ η : ℝ) : ℝ :=
  stepV x ⬝ᵥ linearStepW a τ x ζ η

/-- At zero scale the canceled secant scalar with unit multipliers is one. -/
theorem linearStageSigma_zero (a : ℝ) (x : ℝ × ℝ × ℝ) :
    linearStageSigma a 0 x 1 1 = 1 := by
  simp [linearStageSigma, stepV_def, linearStepW, dotProduct, Fin.sum_univ_two]

/-- The canceled rotation arising from transposed raw rotation in the linear scale chart. -/
private def linearRotation (a τ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![Real.cos (a * τ), τ ^ 2 * linearSinFactor a τ;
    -linearSinFactor a τ, Real.cos (a * τ)]

/-- The factored Hessian stage in the linear scale chart, including the regularized rotation. -/
def linearStageMatrix (a τ : ℝ) (x : ℝ × ℝ × ℝ) (ζ η : ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  linearRotation a τ * factoredHessianStep (stateMatrix x) (stepV x)
    (linearStepW a τ x ζ η) * (linearRotation a τ).transpose

private theorem linearSinFactor_eq_sin_div (a : ℝ) {τ : ℝ} (hτ : 0 < τ) :
    linearSinFactor a τ = Real.sin (a * τ) / τ := by
  by_cases ha : a = 0
  · simp [ha, linearSinFactor]
  · rw [linearSinFactor, Real.sinc_of_ne_zero (mul_ne_zero ha hτ.ne')]
    field_simp [ha, hτ.ne']

private theorem linearCotFactor_eq_mul_cot (a : ℝ) {τ : ℝ} (hτ : 0 < τ) :
    linearCotFactor a τ = τ * Real.cot (a * τ) := by
  rw [linearCotFactor, linearSinFactor_eq_sin_div a hτ, Real.cot_eq_cos_div_sin,
    div_div_eq_mul_div, mul_comm (Real.cos (a * τ)) τ, mul_div_assoc]

private theorem linearScale_mul_invScale {τ : ℝ} (hτ : τ ≠ 0) :
    linearScaleMatrix τ * linearInvScaleMatrix τ = 1 := by
  rw [linearScaleMatrix, linearInvScaleMatrix, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext i
  fin_cases i <;> simp [hτ]

private theorem linearScale_transpose (τ : ℝ) :
    (linearScaleMatrix τ).transpose = linearScaleMatrix τ :=
  Matrix.diagonal_transpose _

private theorem linearInvScale_transpose (τ : ℝ) :
    (linearInvScaleMatrix τ).transpose = linearInvScaleMatrix τ :=
  Matrix.diagonal_transpose _

private theorem omegaOf_rawMatrix (x : ℝ × ℝ × ℝ) (τ : ℝ) :
    omegaOf (AngularScale.rawMatrix τ x) = τ * slope x := by
  rw [omegaOf_def, AngularScale.rawMatrix, slope_def]
  simp only [RealSymmetric2.matrix_eq, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [div_div_eq_mul_div, mul_comm x.2.2, mul_div_assoc]

private theorem linearStepV_transport (x : ℝ × ℝ × ℝ) {τ : ℝ} (hτ : 0 < τ) :
    stepV x = linearInvScaleMatrix τ *ᵥ stepVOf (AngularScale.rawMatrix τ x) := by
  rw [stepV_def, stepVOf_def, omegaOf_rawMatrix x τ]
  ext i
  fin_cases i <;>
    simp [linearInvScaleMatrix, Matrix.mulVec_diagonal, hτ.ne']

private theorem linearStepW_transport (a : ℝ) (x : ℝ × ℝ × ℝ) {τ : ℝ} (hτ : 0 < τ)
    (ζ η : ℝ) :
    linearStepW a τ x ζ η =
      linearScaleMatrix τ *ᵥ stepWOf (AngularScale.rawMatrix τ x) (a * τ) ζ η := by
  rw [linearStepW, linearCotFactor_eq_mul_cot a hτ, stepWOf_def, omegaOf_rawMatrix x τ]
  ext i
  fin_cases i
  all_goals simp [linearScaleMatrix, Matrix.mulVec_diagonal]
  all_goals ring

/-- At positive scale the canceled secant pairing equals the raw polar secant scalar. -/
theorem linearStageSigma_eq_sigmaOf (a : ℝ) (x : ℝ × ℝ × ℝ) {τ : ℝ} (hτ : 0 < τ)
    (ζ η : ℝ) :
    linearStageSigma a τ x ζ η = sigmaOf (AngularScale.rawMatrix τ x) (a * τ) ζ η := by
  have hTS := mul_eq_one_comm.mp (linearScale_mul_invScale hτ.ne')
  rw [linearStageSigma, linearStepV_transport x hτ, linearStepW_transport a x hτ,
    Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, linearInvScale_transpose,
    hTS, Matrix.vecMul_one, sigmaOf_def]

private theorem linearRotation_transport (a : ℝ) {τ : ℝ} (hτ : 0 < τ) :
    linearRotation a τ =
      linearScaleMatrix τ * (rotationMatrix (a * τ)).transpose * linearInvScaleMatrix τ := by
  rw [linearRotation, linearSinFactor_eq_sin_div a hτ, rotationMatrix_def]
  ext i j
  fin_cases i
  all_goals fin_cases j
  all_goals simp only [linearScaleMatrix, linearInvScaleMatrix, Matrix.diagonal_mul,
    Matrix.mul_diagonal, Matrix.transpose_apply, Matrix.of_apply, Fin.zero_eta, Fin.mk_one,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, one_mul, mul_one]
  all_goals field_simp [hτ.ne']

/-- At positive scale the normalized stage is the scaled exact polar DFP update. -/
theorem scaledRawUpdate_eq_linearStageMatrix (a : ℝ) (x : ℝ × ℝ × ℝ)
    {τ : ℝ} (hτ : 0 < τ) (ζ η : ℝ) :
    linearScaleMatrix τ * matrixStep (AngularScale.rawMatrix τ x) (a * τ) ζ η *
        linearScaleMatrix τ = linearStageMatrix a τ x ζ η := by
  have hST := linearScale_mul_invScale hτ.ne'
  have hTS := mul_eq_one_comm.mp hST
  have hbase :
      linearScaleMatrix τ * AngularScale.rawMatrix τ x * linearScaleMatrix τ = stateMatrix x := by
    rw [rawMatrix_eq_congruence]
    simp only [← Matrix.mul_assoc, hST, Matrix.one_mul]
    simp only [Matrix.mul_assoc, hTS, Matrix.mul_one]
  rw [linearStageMatrix, ← hbase, linearStepV_transport x hτ,
    linearStepW_transport a x hτ,
    factoredHessianStep_congr_symm _ _ _ _ _ hST hTS
      (linearScale_transpose τ) (linearInvScale_transpose τ),
    linearRotation_transport a hτ, matrixStep_def]
  change _ = _ * (linearScaleMatrix τ *
    factoredHessianStep (AngularScale.rawMatrix τ x) (stepVOf (AngularScale.rawMatrix τ x))
      (stepWOf (AngularScale.rawMatrix τ x) (a * τ) ζ η) * linearScaleMatrix τ) * _
  rw [factoredHessianStep_def, ← sigmaOf_def]
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose, linearScale_transpose,
    linearInvScale_transpose, Matrix.mul_assoc,
    ← Matrix.mul_assoc (linearInvScaleMatrix τ) (linearScaleMatrix τ),
    ← Matrix.mul_assoc (linearScaleMatrix τ) (linearInvScaleMatrix τ),
    hTS, hST, Matrix.one_mul]

/-- The regularized stage is jointly analytic in the scale and multipliers at
`(0, 1, 1)` when the angular coefficient and the off-diagonal entry are nonzero. -/
private theorem linearStage_joint_analyticAt (a : ℝ) (x : ℝ × ℝ × ℝ)
    (ha : a ≠ 0) (_hC : x.2.1 ≠ 0) :
    AnalyticAt ℝ (fun z : ℝ × ℝ × ℝ ↦ AngularScale.stage a z.1 x z.2.1 z.2.2) (0, 1, 1) := by
  let z₀ : ℝ × ℝ × ℝ := (0, 1, 1)
  have hτ : AnalyticAt ℝ (fun z : ℝ × ℝ × ℝ ↦ z.1) z₀ := analyticAt_fst
  have hζ : AnalyticAt ℝ (fun z : ℝ × ℝ × ℝ ↦ z.2.1) z₀ :=
    analyticAt_fst.comp analyticAt_snd
  have hη : AnalyticAt ℝ (fun z : ℝ × ℝ × ℝ ↦ z.2.2) z₀ :=
    analyticAt_snd.comp analyticAt_snd
  have hAngle : AnalyticAt ℝ (fun z : ℝ × ℝ × ℝ ↦ a * z.1) z₀ :=
    analyticAt_const.mul hτ
  have hAngleZero : a * z₀.1 = 0 := mul_zero a
  have hSinc := Real.analyticAt_sinc_zero.comp_of_eq hAngle hAngleZero
  have hSin : AnalyticAt ℝ (fun z : ℝ × ℝ × ℝ ↦ linearSinFactor a z.1) z₀ :=
    analyticAt_const.mul hSinc
  have hCos := (Real.analyticAt_cos : AnalyticAt ℝ Real.cos 0).comp_of_eq hAngle hAngleZero
  have hSinNe : linearSinFactor a z₀.1 ≠ 0 := by
    simpa [z₀, linearSinFactor, Real.sinc_zero] using ha
  have hCot : AnalyticAt ℝ (fun z : ℝ × ℝ × ℝ ↦ linearCotFactor a z.1) z₀ :=
    hCos.div hSin hSinNe
  have hW0 : AnalyticAt ℝ (fun z : ℝ × ℝ × ℝ ↦ linearStepW a z.1 x z.2.1 z.2.2 0) z₀ := by
    simp only [linearStepW, Matrix.cons_val_zero]
    exact ((hη.sub hζ).mul hCot).sub ((hζ.mul (hτ.pow 2)).mul analyticAt_const)
  have hW1 : AnalyticAt ℝ (fun z : ℝ × ℝ × ℝ ↦ linearStepW a z.1 x z.2.1 z.2.2 1) z₀ := hη
  have hσ : AnalyticAt ℝ (fun z : ℝ × ℝ × ℝ ↦ stepV x ⬝ᵥ linearStepW a z.1 x z.2.1 z.2.2)
      z₀ := by
    simp only [dotProduct, Fin.sum_univ_two]
    exact (analyticAt_const.mul hW0).add (analyticAt_const.mul hW1)
  have hσNe : stepV x ⬝ᵥ linearStepW a z₀.1 x z₀.2.1 z₀.2.2 ≠ 0 :=
    (linearStageSigma_zero a x).trans_ne one_ne_zero
  have hInv := hσ.inv hσNe
  have hCos' : AnalyticAt ℝ (fun z : ℝ × ℝ × ℝ ↦ Real.cos (a * z.1)) z₀ := hCos
  have hstage :
      (fun z : ℝ × ℝ × ℝ ↦ AngularScale.stage a z.1 x z.2.1 z.2.2) =
        (fun z ↦
          let W := linearStageMatrix a z.1 x z.2.1 z.2.2
          (W 0 0, W 0 1, W 1 1)) := by
    funext z
    simp only [AngularScale.stage, linearStageMatrix, linearRotation, linearStepW,
      linearCotFactor, linearSinFactor, stepV_def, stateMatrix_def]
  rw [hstage]
  change AnalyticAt ℝ _ z₀
  simp only [linearStageMatrix, factoredHessianStep_def, linearRotation,
    Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply, Matrix.smul_apply,
    Matrix.sub_apply, Matrix.add_apply, Matrix.vecMulVec_apply, Matrix.one_apply,
    Matrix.of_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  fun_prop

/-- Arbitrary right-convergent multiplier paths tending to one give the
leading-stage coordinate limit at a fixed state with nonzero off-diagonal
entry and nonzero angular coefficient. -/
theorem linearStage_tendsto (a : ℝ) (x : ℝ × ℝ × ℝ) (ha : a ≠ 0)
    (hC : x.2.1 ≠ 0) {ζ η : ℝ → ℝ}
    (hζ : Tendsto ζ (𝓝[>] 0) (𝓝 1)) (hη : Tendsto η (𝓝[>] 0) (𝓝 1)) :
    Tendsto (fun τ ↦ AngularScale.stage a τ x (ζ τ) (η τ)) (𝓝[>] 0)
      (𝓝 (leadingStage a x)) := by
  have hinput : Tendsto (fun τ : ℝ ↦ τ) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hpath : Tendsto (fun τ : ℝ ↦ (τ, ζ τ, η τ)) (𝓝[>] 0) (𝓝 (0, 1, 1)) :=
    hinput.prodMk_nhds (hζ.prodMk_nhds hη)
  simpa only [Function.comp_def, AngularScale.stage_zero] using
    (linearStage_joint_analyticAt a x ha hC).continuousAt.tendsto.comp hpath

/-- For nonzero angular coefficient `a`, the canceled cotangent factor tends to `1 / a`. -/
private theorem linearCotFactor_tendsto (a : ℝ) (ha : a ≠ 0) :
    Tendsto (fun τ ↦ linearCotFactor a τ) (𝓝[>] 0) (𝓝 (1 / a)) := by
  have ht : Tendsto (fun τ : ℝ ↦ τ) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hang : Tendsto (fun τ ↦ a * τ) (𝓝[>] 0) (𝓝 0) := by
    simpa using tendsto_const_nhds.mul ht
  have hsinc := Real.continuous_sinc.continuousAt.tendsto.comp hang
  have hcos := Real.continuous_cos.continuousAt.tendsto.comp hang
  have hsin : Tendsto (fun τ ↦ linearSinFactor a τ) (𝓝[>] 0) (𝓝 a) := by
    simpa [linearSinFactor, Function.comp_def, Real.sinc_zero] using hsinc.const_mul a
  simpa only [linearCotFactor, Function.comp_def, Pi.div_def, Real.cos_zero] using
    hcos.div hsin ha

/-- The normalized secant scalar tends to one along any two right-convergent
multiplier paths tending to one, for nonzero angular coefficient. -/
theorem linearStageSigma_tendsto (a : ℝ) (x : ℝ × ℝ × ℝ) (ha : a ≠ 0)
    {ζ η : ℝ → ℝ} (hζ : Tendsto ζ (𝓝[>] 0) (𝓝 1))
    (hη : Tendsto η (𝓝[>] 0) (𝓝 1)) :
    Tendsto (fun τ ↦ linearStageSigma a τ x (ζ τ) (η τ)) (𝓝[>] 0) (𝓝 1) := by
  have ht : Tendsto (fun τ : ℝ ↦ τ) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hfirst := ((hη.sub hζ).mul (linearCotFactor_tendsto a ha)).sub
    ((hζ.mul (ht.pow 2)).mul_const (slope x))
  have hscalar := (hfirst.const_mul (-slope x)).add hη
  simpa [linearStageSigma, stepV_def, linearStepW, dotProduct, Fin.sum_univ_two] using hscalar

/-- The selected entries of a real Hermitian two-by-two matrix recover the matrix. -/
private theorem stateMatrix_entries (X : Matrix (Fin 2) (Fin 2) ℝ) (hX : X.IsHermitian) :
    stateMatrix (X 0 0, X 0 1, X 1 1) = X := by
  ext i j
  fin_cases i
  all_goals fin_cases j
  all_goals simp [stateMatrix_def, RealSymmetric2.matrix_eq]
  simpa using (congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 1) hX).symm

private theorem linearStageMatrix_isHermitian (a τ : ℝ) (x : ℝ × ℝ × ℝ) (ζ η : ℝ) :
    (linearStageMatrix a τ x ζ η).IsHermitian := by
  let v := stepV x
  let w := linearStepW a τ x ζ η
  let σ := v ⬝ᵥ w
  let A : Matrix (Fin 2) (Fin 2) ℝ := 1 - σ⁻¹ • Matrix.vecMulVec w v
  let B : Matrix (Fin 2) (Fin 2) ℝ := 1 - σ⁻¹ • Matrix.vecMulVec v w
  have hX : (stateMatrix x).IsHermitian := by
    rw [stateMatrix_def]
    exact RealSymmetric2.matrix_isHermitian _ _ _
  have hAB : Aᴴ = B := by
    dsimp [A, B]
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
      Matrix.conjTranspose_smul, Matrix.conjTranspose_vecMulVec]
    simp
  have hleft : (A * stateMatrix x * B).IsHermitian := by
    rw [← hAB]
    exact Matrix.isHermitian_mul_mul_conjTranspose A hX
  have houter : (σ⁻¹ • Matrix.vecMulVec w w).IsHermitian := by
    apply Matrix.IsHermitian.smul
    · apply Matrix.IsHermitian.ext
      intro i j
      simp [Matrix.vecMulVec_apply, mul_comm]
    · exact IsSelfAdjoint.all _
  have hBracket : (factoredHessianStep (stateMatrix x) v w).IsHermitian := by
    rw [factoredHessianStep_def]
    exact hleft.add houter
  simpa only [linearStageMatrix, Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.isHermitian_mul_mul_conjTranspose (linearRotation a τ) hBracket

/-- The symmetric normalized stage matrix is recovered from its three coordinates. -/
private theorem linearStageMatrix_eq_stateMatrix (a τ : ℝ) (x : ℝ × ℝ × ℝ) (ζ η : ℝ) :
    linearStageMatrix a τ x ζ η = stateMatrix (AngularScale.stage a τ x ζ η) := by
  simpa only [AngularScale.stage, linearStageMatrix, linearRotation, linearStepW,
    linearCotFactor, linearSinFactor, stepV_def, stateMatrix_def] using
    (stateMatrix_entries _ (linearStageMatrix_isHermitian a τ x ζ η)).symm

/-- At zero scale and unit multipliers, the stage matrix is the symmetric matrix
of the leading-stage coordinates. -/
theorem linearStageMatrix_zero (a : ℝ) (x : ℝ × ℝ × ℝ) :
    linearStageMatrix a 0 x 1 1 = stateMatrix (leadingStage a x) := by
  rw [linearStageMatrix_eq_stateMatrix, AngularScale.stage_zero]

/-- The limiting matrix has determinant equal to
its preserved first diagonal entry. -/
private theorem limitMatrix_det (A q : ℝ) :
    (RealSymmetric2.matrix A (A * q) (1 + A * q ^ 2)).det = A := by
  simp [RealSymmetric2.matrix_eq, Matrix.det_fin_two]
  ring

/-- The limiting quadratic form is a sum of squares. -/
private theorem limitMatrix_quadratic (A q : ℝ) (v : Fin 2 → ℝ) :
    star v ⬝ᵥ (RealSymmetric2.matrix A (A * q) (1 + A * q ^ 2) *ᵥ v) =
      A * (v 0 + q * v 1) ^ 2 + (v 1) ^ 2 := by
  simp [RealSymmetric2.matrix_eq, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
  ring

/-- A positive first diagonal entry makes the
limiting matrix positive definite. -/
private theorem limitMatrix_posDef {A : ℝ} (hA : 0 < A) (q : ℝ) :
    (RealSymmetric2.matrix A (A * q) (1 + A * q ^ 2)).PosDef := by
  apply Matrix.posDef_iff_dotProduct_mulVec.mpr
  refine ⟨RealSymmetric2.matrix_isHermitian _ _ _, ?_⟩
  intro v hv
  rw [limitMatrix_quadratic]
  by_cases h1 : v 1 = 0
  · have h0 : v 0 ≠ 0 := by
      intro hz
      apply hv
      ext i
      fin_cases i
      · exact hz
      · exact h1
    simpa [h1] using
      mul_pos hA (sq_pos_of_ne_zero h0)
  · exact add_pos_of_nonneg_of_pos (mul_nonneg hA.le (sq_nonneg _))
      (sq_pos_of_ne_zero h1)

/-- For every positive definite symmetric input with positive
off-diagonal entry and every positive angular coefficient, arbitrary multiplier paths
tending to one have an eventually positive raw secant scalar and the stated scaled
raw-update limit. The limiting matrix is positive definite and has determinant `x.1`. -/
theorem singleStepLimitCoordinates (a : ℝ) (x : ℝ × ℝ × ℝ) (ha : 0 < a)
    (hX : (stateMatrix x).PosDef) (hC : 0 < x.2.1) {ζ η : ℝ → ℝ}
    (hζ : Tendsto ζ (𝓝[>] 0) (𝓝 1)) (hη : Tendsto η (𝓝[>] 0) (𝓝 1)) :
    (∀ᶠ τ in 𝓝[>] 0,
      0 < DFP.Polar.sigmaOf (AngularScale.rawMatrix τ x) (a * τ) (ζ τ) (η τ)) ∧
    Tendsto (fun τ ↦ linearScaleMatrix τ *
      DFP.Polar.matrixStep (AngularScale.rawMatrix τ x) (a * τ) (ζ τ) (η τ) *
        linearScaleMatrix τ) (𝓝[>] 0)
      (𝓝 (RealSymmetric2.matrix x.1 (x.1 * (x.2.2 / x.2.1 - a))
        (1 + x.1 * (x.2.2 / x.2.1 - a) ^ 2))) ∧
    (RealSymmetric2.matrix x.1 (x.1 * (x.2.2 / x.2.1 - a))
      (1 + x.1 * (x.2.2 / x.2.1 - a) ^ 2)).PosDef ∧
    (RealSymmetric2.matrix x.1 (x.1 * (x.2.2 / x.2.1 - a))
      (1 + x.1 * (x.2.2 / x.2.1 - a) ^ 2)).det = x.1 := by
  have hpositive := (linearStageSigma_tendsto a x ha.ne' hζ hη).eventually
    (eventually_gt_nhds zero_lt_one)
  have hrawPositive : ∀ᶠ τ in 𝓝[>] 0,
      0 < DFP.Polar.sigmaOf (AngularScale.rawMatrix τ x) (a * τ) (ζ τ) (η τ) := by
    filter_upwards [self_mem_nhdsWithin, hpositive] with τ hτ hσ
    rwa [← linearStageSigma_eq_sigmaOf a x hτ (ζ τ) (η τ)]
  have hmatrix := continuous_stateMatrix.continuousAt.tendsto.comp
    (linearStage_tendsto a x ha.ne' hC.ne' hζ hη)
  have heq : (fun τ ↦ linearScaleMatrix τ *
      DFP.Polar.matrixStep (AngularScale.rawMatrix τ x) (a * τ) (ζ τ) (η τ) *
        linearScaleMatrix τ) =ᶠ[𝓝[>] 0]
      (fun τ ↦ stateMatrix (AngularScale.stage a τ x (ζ τ) (η τ))) := by
    filter_upwards [self_mem_nhdsWithin] with τ hτ
    rw [scaledRawUpdate_eq_linearStageMatrix a x hτ, linearStageMatrix_eq_stateMatrix]
  have hlimit := hmatrix.congr' heq.symm
  have hA : 0 < x.1 := by
    simpa [stateMatrix_def, RealSymmetric2.matrix_eq] using hX.diag_pos (i := 0)
  have hpd := limitMatrix_posDef hA (x.2.2 / x.2.1 - a)
  have hdet := limitMatrix_det x.1 (x.2.2 / x.2.1 - a)
  refine ⟨hrawPositive, ?_, hpd, hdet⟩
  simpa only [Function.comp_def, stateMatrix_def, leadingStage_apply] using hlimit

/-- Suppose `X` is positive definite with `X₀₁ > 0`, the angular coefficient `a`
is positive, and the multiplier paths `ζ` and `η` tend to one from the right.
The exact raw DFP update of `Sτ⁻¹ X Sτ⁻¹` at angle `a * τ` has eventually
positive secant scalar. Scaling the update by `Sτ = diag(τ, 1)` on both sides
gives a positive definite limit with determinant `X₀₀`. -/
theorem singleStepLimit (a : ℝ) (X : Matrix (Fin 2) (Fin 2) ℝ)
    (ha : 0 < a) (hX : X.PosDef) (hC : 0 < X 0 1) {ζ η : ℝ → ℝ}
    (hζ : Tendsto ζ (𝓝[>] 0) (𝓝 1)) (hη : Tendsto η (𝓝[>] 0) (𝓝 1)) :
    (∀ᶠ τ in 𝓝[>] 0,
      0 < DFP.Polar.sigmaOf
        (linearInvScaleMatrix τ * X * linearInvScaleMatrix τ)
        (a * τ) (ζ τ) (η τ)) ∧
    Tendsto (fun τ ↦ linearScaleMatrix τ *
      DFP.Polar.matrixStep
        (linearInvScaleMatrix τ * X * linearInvScaleMatrix τ)
        (a * τ) (ζ τ) (η τ) * linearScaleMatrix τ) (𝓝[>] 0)
      (𝓝 (RealSymmetric2.matrix (X 0 0) (X 0 0 * (X 1 1 / X 0 1 - a))
        (1 + X 0 0 * (X 1 1 / X 0 1 - a) ^ 2))) ∧
    (RealSymmetric2.matrix (X 0 0) (X 0 0 * (X 1 1 / X 0 1 - a))
      (1 + X 0 0 * (X 1 1 / X 0 1 - a) ^ 2)).PosDef ∧
    (RealSymmetric2.matrix (X 0 0) (X 0 0 * (X 1 1 / X 0 1 - a))
      (1 + X 0 0 * (X 1 1 / X 0 1 - a) ^ 2)).det = X 0 0 := by
  have hcoordinates : (stateMatrix (X 0 0, X 0 1, X 1 1)).PosDef := by
    rw [stateMatrix_entries X hX.isHermitian]
    exact hX
  have h := singleStepLimitCoordinates a (X 0 0, X 0 1, X 1 1) ha hcoordinates hC hζ hη
  simpa only [rawMatrix_eq_congruence, stateMatrix_entries X hX.isHermitian] using h

end DFP.Polar.Normalized
