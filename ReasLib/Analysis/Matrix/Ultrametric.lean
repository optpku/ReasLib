/-
Integration reference: https://github.com/lsernau/grh-lean
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Analysis.Normed.Group.Ultra
public import Mathlib.Analysis.Normed.Ring.Lemmas
public import Mathlib.Data.Matrix.Mul

/-! # Ultrametric bounds for matrix multiplication -/

public section

/-- Over an ultrametric normed field, if c ≥ 0 bounds the absolute values of all entries of a
matrix M, then ‖Mx‖ ≤ c‖x‖ in the sup norm for every vector x. -/
theorem Matrix.norm_mulVec_le_of_isUltrametricDist {K l m} [NormedField K] [IsUltrametricDist K] [Fintype l] [Fintype m]
    {M : Matrix l m K} {c} (h : ∀ i j, ‖M i j‖ ≤ c) x (o : 0 ≤ c := by simp) : ‖M.mulVec x‖ ≤
    c * ‖x‖ := by simp [*, pi_norm_le_iff_of_nonneg, mul_le_mul, mul_nonneg, norm_le_pi_norm,
    IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg, M.mulVec_apply_eq_sum]

end
