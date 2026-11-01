import FirstOrderMethodsOptimization_Beck_2017.Chap01.Definition_1_44
import FirstOrderMethodsOptimization_Beck_2017.Chap06.Definition_6_7
import FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_8
import FirstOrderMethodsOptimization_Beck_2017.Chap12.Definition_12_10
import FirstOrderMethodsOptimization_Beck_2017.Chap12.Definition_12_19
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Data.EReal.Basic
import ReasLib.Optimization.Applications.TotalVariation
import ReasLib.MergeRecovery.PrivateAccess

open scoped BigOperators

noncomputable section

section

variable {n : ℕ}

local notation "En" => EuclideanSpace ℝ (Fin n)
local notation "Em" => EuclideanSpace ℝ (Fin (n - 1))

/- This item is `source-facing`: the textbook object is the explicit one-dimensional total
variation denoising objective on `ℝ^n`.

Domain sampling against the nearby Chapter 12 API gives:
- `source-facing`: the adjacent-difference total-variation penalty on `ℝ^n`;
- `core/canonical`: `denoising_problem_objective` and `denoising_problem_optimal_value` from
  Definition 12.10;
- `bridge/view`: the first-difference operator `D[n]` together with the Euclidean `ℓ¹` norm
  `‖·‖₁`, and the explicit finite-sum formula over neighboring coordinates.

Primitive source data are only the standard adjacent constructors `Fin.castSucc` and `Fin.succ`
on `Fin n`. The difference matrix/operator and its canonical adjoint are derived from that
adjacent-edge data, and the denoising objective/optimal value should then reuse the existing
Chapter 12.10 owners rather than rebuilding a parallel specialization on `ℝ^n`. -/

/- The one-dimensional first-difference matrix `D` whose `i`-th row encodes the forward
adjacent difference `x_i - x_(i+1)`. It maps `ℝ^n` to `ℝ^(n-1)`. -/
set_option quotPrecheck false in
notation:max "Dᵀ[" n "]" =>
  (show EuclideanSpace ℝ (Fin (n - 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) from
    (D[n]).adjoint)

/- The finite-difference operator `D` is the Euclidean linear map attached to the matrix
`one_dimensional_total_variation_difference_matrix`. -/
def source0_one_dimensional_total_variation (x : En) : ℝ :=
  ‖D[n] x‖₁

-- Proof sketch: unfold `one_dimensional_total_variation`; the displayed finite sum is exactly its
-- defining formula.
/- Expanding the one-dimensional total-variation regularizer gives the sum of adjacent absolute
differences. -/
theorem source0_one_dimensional_total_variation_def (x : EuclideanSpace ℝ (Fin (n + 1))) :
    source0_one_dimensional_total_variation x =
      ∑ i : Fin n, |x i.castSucc - x i.succ| := by
  -- Expand the `ℓ¹` norm into the finite sum of coordinate absolute values.
  rw [source0_one_dimensional_total_variation, EuclideanSpace.l1Norm_eq_sum_abs]
  -- Each coordinate of `D[n + 1] x` is the adjacent difference from the previous theorem.
  congr with i
  rw [one_dimensional_total_variation_difference_operator_apply]

/- Definition 12.19: for datum `d ∈ ℝ^n` and positive parameter `λ`, encoded by
`lam : PosReal`, the one-dimensional total-variation denoising objective is
`F(x) = (1 / 2) ‖x - d‖_2^2 + λ * ∑_{i=1}^{n-1} |x_(i-1) - x_i|`. -/
@[simp] theorem source0_one_dimensional_total_variation_denoising_objective_apply
    (d x : En) (lam : PosReal) :
    one_dimensional_total_variation_denoising_objective d lam x =
      ((‖x - d‖ ^ (2 : ℕ) / 2 : ℝ) : EReal) +
        ↑((lam : ℝ) * source0_one_dimensional_total_variation x) := by
  -- Unfold the Chapter 12.10 denoising objective specialized to the TV regularizer.
  rfl

end
