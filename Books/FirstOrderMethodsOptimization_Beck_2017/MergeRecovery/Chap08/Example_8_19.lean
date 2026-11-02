import ReasLib.Analysis.Convex.Subdifferential.InnerProduct
import FirstOrderMethodsOptimization_Beck_2017.Chap01.Definition_1_27
import FirstOrderMethodsOptimization_Beck_2017.Chap02.FunctionToEReal
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Theorem_3_4
import FirstOrderMethodsOptimization_Beck_2017.Chap08.Assumption_8_12
import FirstOrderMethodsOptimization_Beck_2017.Chap08.Assumption_8_7
import FirstOrderMethodsOptimization_Beck_2017.Chap08.Definition_8_10
import FirstOrderMethodsOptimization_Beck_2017.Chap08.Example_8_19
import FirstOrderMethodsOptimization_Beck_2017.MergeRecovery.Chap03.Proposition_3_19
import ReasLib.MergeRecovery.PrivateAccess

open Matrix
open WithLp (toLp)
open scoped Matrix

noncomputable section

section

local notation "E" => EuclideanSpace ℝ (Fin 2)

/- The matrix `A = ((1, 2), (3, 4))` from Example 8.19. -/
local notation "fE" => fun x : E ↦ (example_8_19_objective x : EReal)

-- Proof sketch: compute `example_8_19_matrix.toEuclideanLin x`, identify its two coordinates with
-- `x₁ + 2x₂` and `3x₁ + 4x₂`, and rewrite the `ℓ¹` norm on `ℝ²` as the sum of the absolute values
-- of those coordinates.
/- The Example 8.19 objective is the `ℓ¹` norm of `A x`. -/
theorem source0_example_8_19_subgradient_direction_mem (x : E) :
    example_8_19_subgradient_direction x ∈
      innerProductSubdifferentialAt example_8_19_objective x := by
  -- Proposition 3.19 provides the sign-vector subgradient for the affine `ℓ¹` representation.
  simpa [example_8_19_subgradient_direction, example_8_19_objective, example_8_19_matrix,
    Matrix.toLpLin_apply, Fin.sum_univ_two] using!
    source0_transpose_sgn_mem_subdifferentialAt_affine_l1 example_8_19_matrix (0 : E) x

-- Proof sketch: the two sign coordinates in `sgn (A x)` each take only the values `±1`, so the
-- vector `Aᵀ sgn(Ax)` can only be one of the four explicit combinations obtained from those sign
-- pairs.
/- In Example 8.19, the chosen subgradient direction takes only the four values
`(-4, -6)`, `(2, 2)`, `(-2, -2)`, and `(4, 6)`. -/
end
