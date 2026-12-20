/-
Copyright (c) 2026 Zichen Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, ReasLib, ReasBook
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Analytic.Sinc
public import ReasLib.Optimization.DFP.Polar.Normalized.Dynamics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import ReasLib.Optimization.DFP.InverseUpdate.FactoredHessian

/-!
# Polar DFP with independent angular scale and inverse index

The canceled angular stage extends the raw metric update to zero scale.
An independent inverse index controls the shared feedback and the ratio of successive scales.
-/

public section
noncomputable section

open scoped Matrix

namespace DFP.Polar.Normalized.AngularScale

/-- The entries of a raw matrix in the coordinates given by congruence with `diag(τ, 1)`. -/
@[expose] def coordinates (τ : ℝ) (Z : Matrix (Fin 2) (Fin 2) ℝ) : ℝ × ℝ × ℝ :=
  (τ ^ 2 * Z 0 0, τ * Z 0 1, Z 1 1)

/-- Recover the raw symmetric matrix from its three coordinates at scale `τ`. -/
@[expose] def rawMatrix (τ : ℝ) (x : ℝ × ℝ × ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  RealSymmetric2.matrix (x.1 / τ ^ 2) (x.2.1 / τ) x.2.2

/-- Normalizing the reconstructed raw matrix recovers the coordinates at nonzero scale. -/
theorem coordinates_rawMatrix (τ : ℝ) (x : ℝ × ℝ × ℝ) (hτ : τ ≠ 0) :
    coordinates τ (rawMatrix τ x) = x := by
  rcases x with ⟨A, C, V⟩
  simp [coordinates, rawMatrix, RealSymmetric2.matrix_eq, mul_div_cancel₀, hτ]

/-- Reconstruction after normalization recovers the original symmetric matrix at nonzero scale. -/
theorem rawMatrix_coordinates (τ : ℝ) (Z : Matrix (Fin 2) (Fin 2) ℝ)
    (hτ : τ ≠ 0) (hZ : Z.IsHermitian) : rawMatrix τ (coordinates τ Z) = Z := by
  have hsymm : Z 1 0 = Z 0 1 := by simpa using hZ.apply 0 1
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rawMatrix, coordinates, RealSymmetric2.matrix_eq, hsymm, hτ]

/-- Multiplying the scale by `ρ` multiplies the first coordinate by `ρ²`
and the off-diagonal coordinate by `ρ`. -/
@[expose] def rescale (ρ : ℝ) (x : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (ρ ^ 2 * x.1, ρ * x.2.1, x.2.2)

/-- Rescaling the normalized coordinates is equivalent to changing the raw normalization scale. -/
theorem rescale_coordinates (ρ τ : ℝ) (Z : Matrix (Fin 2) (Fin 2) ℝ) :
    rescale ρ (coordinates τ Z) = coordinates (ρ * τ) Z := by
  simp [rescale, coordinates, mul_pow, mul_assoc]

/-- The canceled metric update at angle `a * τ` with gradient multipliers `ζ` and `η`. -/
@[expose] def stage (a τ : ℝ) (x : ℝ × ℝ × ℝ) (ζ η : ℝ) : ℝ × ℝ × ℝ :=
  let θ := a * τ
  let sₐ := a * Real.sinc θ
  let Q := slope x
  let v : Fin 2 → ℝ := ![-Q, 1]
  let w : Fin 2 → ℝ := ![(η - ζ) * (Real.cos θ / sₐ) - ζ * τ ^ 2 * Q, η]
  let P : Matrix (Fin 2) (Fin 2) ℝ := !![Real.cos θ, τ ^ 2 * sₐ; -sₐ, Real.cos θ]
  let W := P * DFP.InverseUpdate.factoredHessianStep
    (RealSymmetric2.matrix x.1 x.2.1 x.2.2) v w * P.transpose
  (W 0 0, W 0 1, W 1 1)

/-- At zero scale and unit gradient multipliers, the canceled stage is the leading stage. -/
theorem stage_zero (a : ℝ) (x : ℝ × ℝ × ℝ) :
    stage a 0 x 1 1 = Normalized.leadingStage a x := by
  have hbracket :
      DFP.InverseUpdate.factoredHessianStep (RealSymmetric2.matrix x.1 x.2.1 x.2.2)
          ![-slope x, 1] ![0, 1] =
        RealSymmetric2.matrix x.1 (x.1 * slope x) (1 + x.1 * slope x ^ 2) := by
    rw [DFP.InverseUpdate.factoredHessianStep_def]
    have hdot : (![-slope x, 1] : Fin 2 → ℝ) ⬝ᵥ ![0, 1] = 1 := by simp
    rw [hdot]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [RealSymmetric2.matrix_eq, Matrix.mul_apply, Matrix.one_apply,
        Fin.sum_univ_two] <;> ring
  simp only [stage, mul_zero, Real.sinc_zero, mul_one, Real.cos_zero, sub_self,
    zero_mul, zero_pow (by decide : (2 : ℕ) ≠ 0), hbracket,
    Normalized.leadingStage_apply, ← slope_def]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
    simp [RealSymmetric2.matrix_eq, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two] <;>
    ring

private theorem factoredHessianStep_transport
    (S T X : Matrix (Fin 2) (Fin 2) ℝ) (v w : Fin 2 → ℝ)
    (hST : S * T = 1) (hTS : T * S = 1)
    (hS : S.transpose = S) (hT : T.transpose = T) :
    DFP.InverseUpdate.factoredHessianStep (S * X * S) (T *ᵥ v) (S *ᵥ w) =
      S * DFP.InverseUpdate.factoredHessianStep X v w * S := by
  let σ := v ⬝ᵥ w
  have hdot : (T *ᵥ v) ⬝ᵥ (S *ᵥ w) = σ := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose T v, hT,
      Matrix.vecMul_vecMul, hTS, Matrix.vecMul_one]
  -- Transport each rank-one term through the two matrix actions.
  have hwv :
      Matrix.vecMulVec (S *ᵥ w) (T *ᵥ v) =
        S * Matrix.vecMulVec w v * T := by
    rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul]
    rw [← Matrix.vecMul_transpose T v, hT]
  have hvw :
      Matrix.vecMulVec (T *ᵥ v) (S *ᵥ w) =
        T * Matrix.vecMulVec v w * S := by
    rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul]
    rw [← Matrix.vecMul_transpose S w, hS]
  have hww :
      Matrix.vecMulVec (S *ᵥ w) (S *ᵥ w) =
        S * Matrix.vecMulVec w w * S := by
    rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul]
    rw [← Matrix.vecMul_transpose S w, hS]
  -- Factor each transformed rank-one correction before cancelling S and T.
  have hfactor (A : Matrix (Fin 2) (Fin 2) ℝ) :
      1 - σ⁻¹ • (S * A * T) =
        S * (1 - σ⁻¹ • A) * T := by
    calc
      1 - σ⁻¹ • (S * A * T) =
          S * T - σ⁻¹ • (S * A * T) := by rw [hST]
      _ = S * (1 - σ⁻¹ • A) * T := by
        simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
          Matrix.smul_mul, Matrix.mul_one]
  have hfactor' (A : Matrix (Fin 2) (Fin 2) ℝ) :
      1 - σ⁻¹ • (T * A * S) =
        T * (1 - σ⁻¹ • A) * S := by
    calc
      1 - σ⁻¹ • (T * A * S) =
          T * S - σ⁻¹ • (T * A * S) := by rw [hTS]
      _ = T * (1 - σ⁻¹ • A) * S := by
        simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
          Matrix.smul_mul, Matrix.mul_one]
  rw [DFP.InverseUpdate.factoredHessianStep_def, DFP.InverseUpdate.factoredHessianStep_def,
    hdot, hwv, hvw, hww, hfactor, hfactor']
  simp only [Matrix.mul_assoc, Matrix.mul_add, Matrix.mul_smul]
  simp only [← Matrix.mul_assoc, hTS, hST, Matrix.one_mul]
  rw [Matrix.add_mul, Matrix.smul_mul]

private lemma scaledRotationCongruence
    (S T R B : Matrix (Fin 2) (Fin 2) ℝ)
    (hST : S * T = 1) (hTS : T * S = 1)
    (hS : S.transpose = S) (hT : T.transpose = T) :
    (S * R.transpose * T) * (S * B * S) *
        (S * R.transpose * T).transpose =
      S * (R.transpose * B * R) * S := by
  -- Cancel the inverse scale separately on the two sides of the bracket.
  have hleft : (S * R.transpose * T) * S = S * R.transpose := by
    simp only [Matrix.mul_assoc, hTS, Matrix.mul_one]
  have hright : S * (S * R.transpose * T).transpose = R * S := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, hT,
      Matrix.transpose_transpose, hS, ← Matrix.mul_assoc, hST,
      Matrix.one_mul]
  calc
    (S * R.transpose * T) * (S * B * S) *
        (S * R.transpose * T).transpose =
        ((S * R.transpose * T) * S) * B *
          (S * (S * R.transpose * T).transpose) := by
      simp only [Matrix.mul_assoc]
    _ = (S * R.transpose) * B * (R * S) := by rw [hleft, hright]
    _ = S * (R.transpose * B * R) * S := by
      simp only [Matrix.mul_assoc]

/-- At positive angular scale, the canceled unit-angle stage gives the exact normalized
raw update of a symmetric matrix. -/
theorem coordinates_matrixStep (τ : ℝ) (Z : Matrix (Fin 2) (Fin 2) ℝ) (ζ η : ℝ)
    (hτ : 0 < τ) (hZ : Z.IsHermitian) :
    coordinates τ (DFP.Polar.matrixStep Z τ ζ η) =
      stage 1 τ (coordinates τ Z) ζ η := by
  let S : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![τ, 1]
  let T : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![τ⁻¹, 1]
  have hST : S * T = 1 := by
    dsimp only [S, T]
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext i
    fin_cases i <;> simp [hτ.ne']
  have hTS := mul_eq_one_comm.mp hST
  have hS : S.transpose = S := Matrix.diagonal_transpose _
  have hT : T.transpose = T := Matrix.diagonal_transpose _
  have hsymm : Z 1 0 = Z 0 1 := by simpa using hZ.apply 0 1
  have hmatrix : RealSymmetric2.matrix (coordinates τ Z).1 (coordinates τ Z).2.1
      (coordinates τ Z).2.2 = S * Z * S := by
    ext i j
    simp only [S, Matrix.mul_diagonal, Matrix.diagonal_mul]
    fin_cases i <;> fin_cases j <;>
      simp [coordinates, RealSymmetric2.matrix_eq, hsymm] <;> ring
  have hslope : τ * slope (coordinates τ Z) = DFP.Polar.omegaOf Z := by
    rw [slope_def, DFP.Polar.omegaOf_def]
    change τ * (Z 1 1 / (τ * Z 0 1)) = Z 1 1 / Z 0 1
    rw [div_mul_eq_div_div_swap, mul_div_cancel₀ _ hτ.ne']
  have hv : ![-slope (coordinates τ Z), 1] = T *ᵥ DFP.Polar.stepVOf Z := by
    funext i
    fin_cases i
    · simp [T, DFP.Polar.stepVOf_def, Matrix.mulVec_diagonal]
      rw [← hslope]
      field_simp [hτ.ne']
    · simp [T, DFP.Polar.stepVOf_def, Matrix.mulVec_diagonal]
  have hcot : Real.cos τ / Real.sinc τ = τ * Real.cot τ := by
    rw [Real.sinc_of_ne_zero hτ.ne', Real.cot_eq_cos_div_sin, div_div_eq_mul_div]
    simp only [div_eq_mul_inv]
    ring
  have hw : ![(η - ζ) * (Real.cos τ / Real.sinc τ) - ζ * τ ^ 2 *
      slope (coordinates τ Z), η] = S *ᵥ DFP.Polar.stepWOf Z τ ζ η := by
    funext i
    fin_cases i
    · simp [S, DFP.Polar.stepWOf_def, Matrix.mulVec_diagonal, hcot]
      rw [← hslope]
      ring
    · simp [S, DFP.Polar.stepWOf_def, Matrix.mulVec_diagonal]
  have hrot : (!![Real.cos τ, τ ^ 2 * Real.sinc τ; -Real.sinc τ, Real.cos τ] :
      Matrix (Fin 2) (Fin 2) ℝ) = S * (DFP.Polar.rotationMatrix τ).transpose * T := by
    rw [DFP.Polar.rotationMatrix_def, Real.sinc_of_ne_zero hτ.ne']
    ext i j
    simp only [S, T, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.transpose_apply]
    fin_cases i <;> fin_cases j <;> simp <;> field_simp [hτ.ne']
  simp only [stage, one_mul, hmatrix, hv, hw, hrot, factoredHessianStep_transport
    S T Z _ _ hST hTS hS hT, scaledRotationCongruence S T _ _ hST hTS hS hT]
  have hraw : DFP.Polar.matrixStep Z τ ζ η =
      (DFP.Polar.rotationMatrix τ).transpose *
        DFP.InverseUpdate.factoredHessianStep Z (DFP.Polar.stepVOf Z)
          (DFP.Polar.stepWOf Z τ ζ η) * DFP.Polar.rotationMatrix τ := by
    rw [DFP.Polar.matrixStep_def, DFP.InverseUpdate.factoredHessianStep_def,
      DFP.Polar.sigmaOf_def]
  rw [← hraw]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  all_goals simp [coordinates, S]
  ring

/-- The ratio of successive angular scales with exponent `p` and inverse index `s`. -/
@[expose] def scaleRatio (p s : ℝ) : ℝ :=
  Real.exp (-p * Real.log (1 + s))

/-- On the positive branch, the scale ratio equals the real power with exponent `-p`. -/
theorem scaleRatio_eq_rpow (p s : ℝ) (hs : 0 < 1 + s) :
    scaleRatio p s = (1 + s) ^ (-p) := by
  rw [scaleRatio, Real.rpow_def_of_pos hs, mul_comm]

/-- The intermediate gradient multiplier determined by the incoming diagonal `γ`. -/
@[expose] def feedback (g : ℝ → ℝ) (s γ : ℝ) : ℝ :=
  Real.exp (-s * g γ)

/-- Two ordered angular stages share the multiplier evaluated at the incoming diagonal. -/
@[expose] def twoStep (a b : ℝ) (g : ℝ → ℝ) (τ s : ℝ) (x : ℝ × ℝ × ℝ) :
    ℝ × ℝ × ℝ :=
  let m := feedback g s x.1
  stage b τ (stage a τ x 1 m) m 1

/-- At positive scale, two equal-angle raw updates of a symmetric matrix normalize to the
two unit-angle stages with a shared multiplier computed from the incoming diagonal. -/
theorem coordinates_twoStep (g : ℝ → ℝ) (τ s : ℝ) (Z : Matrix (Fin 2) (Fin 2) ℝ)
    (hτ : 0 < τ) (hZ : Z.IsHermitian) :
    let m := feedback g s (coordinates τ Z).1
    coordinates τ (DFP.Polar.matrixStep (DFP.Polar.matrixStep Z τ 1 m) τ m 1) =
      twoStep 1 1 g τ s (coordinates τ Z) := by
  let m := feedback g s (coordinates τ Z).1
  change coordinates τ (DFP.Polar.matrixStep (DFP.Polar.matrixStep Z τ 1 m) τ m 1) = _
  have hmiddle := DFP.Polar.matrixStep_isHermitian Z τ 1 m hZ
  rw [twoStep, coordinates_matrixStep τ _ m 1 hτ hmiddle,
    coordinates_matrixStep τ Z 1 m hτ hZ]

/-- The two-step update expressed at the next angular scale. -/
@[expose] def cycleMap (p a b : ℝ) (g : ℝ → ℝ) (τ s : ℝ) (x : ℝ × ℝ × ℝ) :
    ℝ × ℝ × ℝ :=
  rescale (scaleRatio p s) (twoStep a b g τ s x)

/-- At zero scale and inverse index, the cycle is the composition of the leading stages. -/
theorem cycleMap_zero (p a b : ℝ) (g : ℝ → ℝ) (x : ℝ × ℝ × ℝ) :
    cycleMap p a b g 0 0 x = Normalized.leadingStage b (Normalized.leadingStage a x) := by
  simp [cycleMap, twoStep, feedback, scaleRatio, stage_zero, rescale]

private theorem unitStageAlong_analyticAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {τ : E → ℝ} {X : E → ℝ × ℝ × ℝ} {ζ η : E → ℝ} {z : E}
    (hτ : AnalyticAt ℝ τ z) (hX : AnalyticAt ℝ X z)
    (hζ : AnalyticAt ℝ ζ z) (hη : AnalyticAt ℝ η z)
    (hτ0 : τ z = 0) (hζ1 : ζ z = 1) (hη1 : η z = 1) (hC : (X z).2.1 ≠ 0) :
    AnalyticAt ℝ (fun y ↦ stage 1 (τ y) (X y) (ζ y) (η y)) z := by
  have hA : AnalyticAt ℝ (fun y ↦ (X y).1) z := analyticAt_fst.comp hX
  have hCV : AnalyticAt ℝ (fun y ↦ (X y).2) z := analyticAt_snd.comp hX
  have hC' : AnalyticAt ℝ (fun y ↦ (X y).2.1) z := analyticAt_fst.comp hCV
  have hV : AnalyticAt ℝ (fun y ↦ (X y).2.2) z := analyticAt_snd.comp hCV
  have hQ : AnalyticAt ℝ (fun y ↦ slope (X y)) z := by
    simp only [slope_def]
    exact hV.div hC' hC
  have hsin : AnalyticAt ℝ (fun y ↦ Real.sinc (τ y)) z :=
    Real.analyticAt_sinc_zero.comp_of_eq hτ hτ0
  have hcos : AnalyticAt ℝ (fun y ↦ Real.cos (τ y)) z := Real.analyticAt_cos.comp hτ
  let w := fun y ↦ (η y - ζ y) * (Real.cos (τ y) / Real.sinc (τ y)) -
    ζ y * τ y ^ 2 * slope (X y)
  have hw : AnalyticAt ℝ w z := by
    have hc := hcos.div hsin (by simp [hτ0, Real.sinc_zero])
    exact ((hη.sub hζ).mul hc).sub ((hζ.mul (hτ.pow 2)).mul hQ)
  have hw0 : w z = 0 := by simp [w, hτ0, hζ1, hη1]
  have hσ : AnalyticAt ℝ (fun y ↦ -slope (X y) * w y + η y) z :=
    (hQ.neg.mul hw).add hη
  have hσ_ne : -slope (X z) * w z + η z ≠ 0 := by simp [hw0, hη1]
  have hdot (y : E) :
      (![-slope (X y), 1] : Fin 2 → ℝ) ⬝ᵥ ![w y, η y] =
        -slope (X y) * w y + η y := by simp [dotProduct, Fin.sum_univ_two]
  simp only [stage, one_mul]
  change AnalyticAt ℝ
    (fun y ↦
      let P : Matrix (Fin 2) (Fin 2) ℝ :=
        !![Real.cos (τ y), τ y ^ 2 * Real.sinc (τ y); -Real.sinc (τ y), Real.cos (τ y)]
      let W := P * DFP.InverseUpdate.factoredHessianStep
        (RealSymmetric2.matrix (X y).1 (X y).2.1 (X y).2.2)
        ![-slope (X y), 1] ![w y, η y] * P.transpose
      (W 0 0, W 0 1, W 1 1)) z
  simp only [DFP.InverseUpdate.factoredHessianStep_def, hdot, Matrix.mul_apply,
    Fin.sum_univ_two, Matrix.transpose_apply, Matrix.smul_apply, Matrix.sub_apply,
    Matrix.add_apply, Matrix.vecMulVec_apply, Matrix.one_apply, Matrix.of_apply,
    smul_eq_mul, RealSymmetric2.matrix_eq, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.zero_ne_one, (by decide : (1 : Fin 2) ≠ 0),
    if_true, if_false]
  fun_prop (disch := exact hσ_ne)

/-- The canceled unit-angle stage is jointly analytic in scale, state, and both multipliers
at zero scale and unit multipliers if the off-diagonal entry is nonzero. -/
theorem unitStage_analyticAt (x : ℝ × ℝ × ℝ) (hC : x.2.1 ≠ 0) :
    AnalyticAt ℝ (fun z : ℝ × (ℝ × ℝ × ℝ) × ℝ × ℝ ↦ stage 1 z.1 z.2.1 z.2.2.1 z.2.2.2)
      (0, x, 1, 1) :=
  unitStageAlong_analyticAt analyticAt_fst (analyticAt_fst.comp analyticAt_snd)
    (analyticAt_fst.comp (analyticAt_snd.comp analyticAt_snd))
    (analyticAt_snd.comp (analyticAt_snd.comp analyticAt_snd)) rfl rfl rfl hC

/-- At zero scale and inverse index, the unit-angle cycle is jointly analytic when
the feedback is analytic and both limiting stage inputs have nonzero off-diagonal entries. -/
theorem unitCycleMap_analyticAt (p : ℝ) (g : ℝ → ℝ) (x : ℝ × ℝ × ℝ)
    (hC : x.2.1 ≠ 0) (hC' : (Normalized.leadingStage 1 x).2.1 ≠ 0)
    (hg : AnalyticAt ℝ g x.1) :
    AnalyticAt ℝ (fun z : (ℝ × ℝ) × (ℝ × ℝ × ℝ) ↦
      cycleMap p 1 1 g z.1.1 z.1.2 z.2) ((0, 0), x) := by
  let z₀ : (ℝ × ℝ) × (ℝ × ℝ × ℝ) := ((0, 0), x)
  have hτ : AnalyticAt ℝ (fun z ↦ z.1.1) z₀ := analyticAt_fst.comp analyticAt_fst
  have hs : AnalyticAt ℝ (fun z ↦ z.1.2) z₀ := analyticAt_snd.comp analyticAt_fst
  have hX : AnalyticAt ℝ (fun z ↦ z.2) z₀ := analyticAt_snd
  have hA : AnalyticAt ℝ (fun z ↦ z.2.1) z₀ := analyticAt_fst.comp hX
  let m := fun z : (ℝ × ℝ) × (ℝ × ℝ × ℝ) ↦ feedback g z.1.2 z.2.1
  have hm : AnalyticAt ℝ m z₀ := (hs.neg.mul (hg.comp_of_eq hA rfl)).rexp'
  have hm₀ : m z₀ = 1 := by simp [m, z₀, feedback]
  let Y := fun z : (ℝ × ℝ) × (ℝ × ℝ × ℝ) ↦ stage 1 z.1.1 z.2 1 (m z)
  have hY : AnalyticAt ℝ Y z₀ :=
    unitStageAlong_analyticAt hτ hX analyticAt_const hm rfl rfl hm₀ hC
  have hYC : (Y z₀).2.1 ≠ 0 := by
    change (stage 1 0 x 1 (m z₀)).2.1 ≠ 0
    rwa [hm₀, stage_zero]
  have hZ := unitStageAlong_analyticAt hτ hY hm analyticAt_const rfl hm₀ rfl hYC
  have hρ : AnalyticAt ℝ (fun z ↦ scaleRatio p z.1.2) z₀ := by
    have hArg : AnalyticAt ℝ (fun z ↦ 1 + z.1.2) z₀ := analyticAt_const.add hs
    have hLog : AnalyticAt ℝ (fun z ↦ Real.log (1 + z.1.2)) z₀ :=
      (analyticAt_log (x := 1) zero_lt_one).comp_of_eq hArg (by simp [z₀])
    exact (analyticAt_const.mul hLog).rexp'
  have hD := analyticAt_fst.comp hZ
  have hCV := analyticAt_snd.comp hZ
  have hOff := analyticAt_fst.comp hCV
  have hV := analyticAt_snd.comp hCV
  exact ((hρ.pow 2).mul hD).prod ((hρ.mul hOff).prod hV)

end DFP.Polar.Normalized.AngularScale
