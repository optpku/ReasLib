module

public import ReasLib.Optimization.BFGS.InverseUpdate.Compact
public import ReasLib.Optimization.DFP.InverseUpdate.ColumnFormula
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section

namespace Broyden
open Matrix
noncomputable section
variable {n : ℕ}

/-- The Broyden inverse-Hessian family interpolates the inverse DFP and BFGS updates. -/
def inverseUpdate (H : Matrix (Fin n) (Fin n) ℝ) (s y : EuclideanSpace ℝ (Fin n))
    (φ : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (1 - φ) • dfpInverseUpdate H s y + φ • bfgsInverseUpdate H s y

/-- Difference of the normalized displacement and inverse-metric secant vectors. -/
def selfScalingCorrection (H : Matrix (Fin n) (Fin n) ℝ)
    (s y : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  (dotProduct s y)⁻¹ • s - (dotProduct y (H.mulVec y))⁻¹ • H.toEuclideanLin y

/-- Inverse self-scaling variable-metric update with interpolation parameter φ and scale γ. -/
def selfScalingInverseUpdate (H : Matrix (Fin n) (Fin n) ℝ)
    (s y : EuclideanSpace ℝ (Fin n)) (φ γ : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  γ • (dfpInverseUpdate H s y + (φ * dotProduct y (H.mulVec y)) •
    Matrix.vecMulVec (selfScalingCorrection H s y) (selfScalingCorrection H s y)) +
    ((1 - γ) * (dotProduct s y)⁻¹) • Matrix.vecMulVec s s

/-- A unit self-scaling factor recovers the ordinary inverse Broyden update. -/
theorem selfScalingInverseUpdate_one
    {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsSymm) (s y : EuclideanSpace ℝ (Fin n)) (φ : ℝ)
    (hyHy : dotProduct y (H.mulVec y) ≠ 0) :
    selfScalingInverseUpdate H s y φ 1 = inverseUpdate H s y φ := by
  have hyH : y ᵥ* H = H *ᵥ y := by
    simpa [hH.eq] using (Matrix.vecMul_transpose H y)
  have hcorr :
      (dotProduct y (H.mulVec y)) •
          Matrix.vecMulVec (selfScalingCorrection H s y) (selfScalingCorrection H s y) =
        (dotProduct y (H.mulVec y) * (dotProduct s y)⁻¹ * (dotProduct s y)⁻¹) •
            Matrix.vecMulVec s s
          - (dotProduct s y)⁻¹ •
              (Matrix.vecMulVec s (H.mulVec y) + Matrix.vecMulVec (H.mulVec y) s)
          + (dotProduct y (H.mulVec y))⁻¹ •
              Matrix.vecMulVec (H.mulVec y) (H.mulVec y) := by
    by_cases hsy : dotProduct s y = 0
    · ext i j
      simp [selfScalingCorrection, Matrix.vecMulVec_apply, hsy]
      field_simp [hyHy]
    · ext i j
      simp [selfScalingCorrection, Matrix.vecMulVec_apply]
      field_simp [hsy, hyHy]
      ring_nf
  rw [selfScalingInverseUpdate]
  rw [inverseUpdate, bfgsInverseUpdate_eq_inverseUpdate, BFGS.inverseUpdate_eq_expandedForm]
  rw [Matrix.vecMulVec_mul, hyH, Matrix.mul_vecMulVec]
  rw [dfpInverseUpdate, ← smul_smul, hcorr]
  ext i j
  simp [Matrix.vecMulVec_apply]
  ring

end
end Broyden
