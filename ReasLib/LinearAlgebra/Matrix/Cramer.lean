module
public import Mathlib.Data.Real.Basic

public import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib



public section

open scoped BigOperators Matrix

section
variable {m n : ℕ}

/-- `cramer` commutes with the integer-to-real coercion. -/
lemma Matrix.cramer_int_cast
    {k : ℕ}
    (M : Matrix (Fin k) (Fin k) ℤ)
    (v : Fin k → ℤ) :
    (fun i ↦ ((M.cramer v) i : ℝ)) =
      (M.map (Int.castRingHom ℝ)).cramer (fun i ↦ (v i : ℝ)) := by
  ext i
  -- Expand both sides through Cramer's determinant formula.
  rw [Matrix.cramer_apply, Matrix.cramer_apply]
  calc
    (((M.updateCol i v).det : ℤ) : ℝ) =
        (((M.updateCol i v).map (Int.castRingHom ℝ)).det : ℝ) := by
          simpa using (RingHom.map_det (Int.castRingHom ℝ) (M.updateCol i v))
    _ = (((M.map (Int.castRingHom ℝ)).updateCol i ((Int.castRingHom ℝ) ∘ v)).det : ℝ) := by
          rw [Matrix.map_updateCol]
    _ = (((M.map (Int.castRingHom ℝ)).updateCol i (fun j ↦ (v j : ℝ))).det : ℝ) := by
          rfl

end
