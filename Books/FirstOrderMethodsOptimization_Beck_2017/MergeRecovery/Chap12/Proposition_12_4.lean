import FirstOrderMethodsOptimization_Beck_2017.Chap06.Definition_6_1
import FirstOrderMethodsOptimization_Beck_2017.Chap06.Definition_6_2
import FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_19
import FirstOrderMethodsOptimization_Beck_2017.Chap06.Lemma_6_5
import FirstOrderMethodsOptimization_Beck_2017.Chap06.Proposition_6_2_1
import FirstOrderMethodsOptimization_Beck_2017.Chap12.Algorithm_12_12.Spaces
import FirstOrderMethodsOptimization_Beck_2017.Chap12.Definition_12_10
import FirstOrderMethodsOptimization_Beck_2017.Chap12.Proposition_12_4
import ReasLib.MergeRecovery.PrivateAccess

open scoped BigOperators Matrix Matrix.Norms.Frobenius
open TwoDimensionalTV WithLp

noncomputable section

section

variable {m n : ℕ}

/- Semantic search note: `lean_leansearch` was unavailable in this environment, so this file uses
the Chapter 12 `TwoDimensionalTV` space owners together with mathlib's canonical `WithLp 2`
product owner for the horizontal/vertical dual pair. -/

/- The raw horizontal forward-difference array `p^x`. -/
private def source0_horizontal_difference_data (x : MatrixSpace m n) : HorizontalSpace m n :=
  fun i j ↦ x i (Fin.castLE (Nat.sub_le n 1) j) - x i ⟨(j : ℕ) + 1, by omega⟩

/- The raw horizontal forward-difference array is additive in `x`. -/
private def source0_vertical_difference_data (x : MatrixSpace m n) : VerticalSpace m n :=
  fun i j ↦ x (Fin.castLE (Nat.sub_le m 1) i) j - x ⟨(i : ℕ) + 1, by omega⟩ j

/- The raw vertical forward-difference array is additive in `x`. -/
set_option quotPrecheck false in
notation:max "A[" m "," n "]" =>
  (show MatrixSpace m n →ₗ[ℝ] DualSpace m n from
    two_dimensional_total_variation_difference)

/- Textbook notation for the Hilbert adjoint of the two-dimensional TV difference operator. -/
set_option quotPrecheck false in
notation:max "Aᵀ[" m "," n "]" =>
  (A[m, n]).adjoint

/- The first component of `A(x)` is the horizontal-difference array `p^x`. -/
attribute [simp] two_dimensional_total_variation_denoising_problem_objective_apply

/- The isotropic two-dimensional total-variation regularizer `g₁` on the canonical `L²`
product of the horizontal and vertical difference spaces. -/
private def source0_isotropic_proximal_objective_sum_rhs
    (lam : ℝ) (p u : HorizontalSpace m n) (q v : VerticalSpace m n) : ℝ :=
  (∑ i : Fin (m - 1), ∑ j : Fin (n - 1),
      (lam *
          Real.sqrt
            (u (Fin.castLE (Nat.sub_le m 1) i) j ^ (2 : ℕ) +
              v i (Fin.castLE (Nat.sub_le n 1) j) ^ (2 : ℕ)) +
        (1 / 2 : ℝ) *
          (u (Fin.castLE (Nat.sub_le m 1) i) j -
              p (Fin.castLE (Nat.sub_le m 1) i) j) ^ (2 : ℕ) +
        (1 / 2 : ℝ) *
          (v i (Fin.castLE (Nat.sub_le n 1) j) -
              q i (Fin.castLE (Nat.sub_le n 1) j)) ^ (2 : ℕ) : ℝ)) +
    (∑ i : Fin m, ∑ j : Fin (n - 1),
      if hi : (i : ℕ) + 1 < m then
        (0 : ℝ)
      else
        (lam * |u i j| + (1 / 2 : ℝ) * (u i j - p i j) ^ (2 : ℕ) : ℝ)) +
    (∑ i : Fin (m - 1), ∑ j : Fin n,
      if hj : (j : ℕ) + 1 < n then
        (0 : ℝ)
      else
        (lam * |v i j| + (1 / 2 : ℝ) * (v i j - q i j) ^ (2 : ℕ) : ℝ))

/- Helper for Proposition 12.4: in `ℝ`, the isotropic TV proximal objective already has the
canonical interior-pair plus boundary-scalar decomposition used by the source proof. -/
private def source0_horizontal_update (x : HorizontalSpace m n) (i : Fin m) (j : Fin (n - 1)) (a : ℝ) : HorizontalSpace m n :=
  Function.update x i (Function.update (x i) j a)

/- Helper for Proposition 12.4: updating one vertical entry changes a double sum only at that
entry. -/
private def source0_vertical_update (x : VerticalSpace m n) (i : Fin (m - 1)) (j : Fin n) (a : ℝ) : VerticalSpace m n :=
  Function.update x i (Function.update (x i) j a)

/- Helper for Proposition 12.4: a horizontal single-entry update rewrites the horizontal double
sum as the changed summand plus the unchanged remainder. -/
end
