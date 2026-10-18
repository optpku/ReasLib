import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Example_2_7
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_9973cac854a0c28093d5eb01







-- Declarations for this item will be appended below by the statement pipeline.

universe u

open Matrix
open PointedCone

noncomputable section

section

variable {m n : ℕ}

/-  The cone cut out by the coordinatewise inequalities `A *ᵥ x ≤ 0`, realized as the preimage of
the positive cone under the matrix linear map. -/

abbrev recovered_0 (A : Matrix (Fin m) (Fin n) ℝ) : PointedCone ℝ (Fin n → ℝ) :=
  (positive ℝ (Fin m → ℝ)).comap (-A).mulVecLin

/-  The Euclidean-dual realization of `transpose_nonnegative_cone A`, transported along
`dotProductEquiv ℝ (Fin n)`. -/

example : @recovered_0 = @_root_.matrix_nonpositive_cone := rfl
#print axioms recovered_0

abbrev recovered_1 (A : Matrix (Fin m) (Fin n) ℝ) :
    Set (Module.Dual ℝ (Fin n → ℝ)) :=
  ((transpose_nonnegative_cone A).map (dotProductEquiv ℝ (Fin n)) :
    PointedCone ℝ (Module.Dual ℝ (Fin n → ℝ)))

@[simp]

example : @recovered_1 = @_root_.transpose_nonnegative_dual_cone := rfl
#print axioms recovered_1

theorem recovered_2 (A : Matrix (Fin m) (Fin n) ℝ) (x : Fin n → ℝ) :
    x ∈ matrix_nonpositive_cone A ↔ A *ᵥ x ≤ (0 : Fin m → ℝ) := by
  first
  | exact _root_.mem_matrix_nonpositive_cone
  | exact _root_.mem_matrix_nonpositive_cone (A := A) (x := x)
  | solve | apply _root_.mem_matrix_nonpositive_cone <;> assumption

#print axioms recovered_2

theorem recovered_3
    (A : Matrix (Fin m) (Fin n) ℝ) (y : Module.Dual ℝ (Fin n → ℝ)) :
    y ∈ transpose_nonnegative_dual_cone A ↔
      ∃ z ∈ Set.Ici (0 : Fin m → ℝ), dotProductEquiv ℝ (Fin n) (Aᵀ *ᵥ z) = y := by
  first
  | exact _root_.mem_transpose_nonnegative_dual_cone
  | exact _root_.mem_transpose_nonnegative_dual_cone (A := A) (y := y)
  | solve | apply _root_.mem_transpose_nonnegative_dual_cone <;> assumption

#print axioms recovered_3

theorem recovered_4
    (y : Module.Dual ℝ (Fin n → ℝ)) (x : Fin n → ℝ) :
    dotProduct ((dotProductEquiv ℝ (Fin n)).symm y) x = y x := by
  first
  | exact _root_.dotProduct_dotProductEquiv_symm_apply
  | exact _root_.dotProduct_dotProductEquiv_symm_apply (y := y) (x := x)
  | solve | apply _root_.dotProduct_dotProductEquiv_symm_apply <;> assumption

#print axioms recovered_4

theorem recovered_5
    (A : Matrix (Fin m) (Fin n) ℝ) (y : Module.Dual ℝ (Fin n → ℝ)) :
    y ∈ (matrix_nonpositive_cone A).polarCone ↔
      ∀ x : Fin n → ℝ, A *ᵥ x ≤ (0 : Fin m → ℝ) →
        dotProduct ((dotProductEquiv ℝ (Fin n)).symm y) x ≤ 0 := by
  first
  | exact _root_.mem_polar_cone_matrix_nonpositive_cone_iff
  | exact _root_.mem_polar_cone_matrix_nonpositive_cone_iff (A := A) (y := y)
  | solve | apply _root_.mem_polar_cone_matrix_nonpositive_cone_iff <;> assumption

#print axioms recovered_5

theorem recovered_6
    (A : Matrix (Fin m) (Fin n) ℝ) (y : Module.Dual ℝ (Fin n → ℝ)) :
    (∀ x : Fin n → ℝ, A *ᵥ x ≤ (0 : Fin m → ℝ) →
        dotProduct ((dotProductEquiv ℝ (Fin n)).symm y) x ≤ 0) ↔
      y ∈ transpose_nonnegative_dual_cone A := by
  first
  | exact _root_.farkasImplication_iff_memTransposeNonnegativeDualCone
  | exact _root_.farkasImplication_iff_memTransposeNonnegativeDualCone (A := A) (y := y)
  | solve | apply _root_.farkasImplication_iff_memTransposeNonnegativeDualCone <;> assumption

#print axioms recovered_6

theorem recovered_7
    (A : Matrix (Fin m) (Fin n) ℝ) :
    (matrix_nonpositive_cone A).polarCone = transpose_nonnegative_dual_cone A := by
  first
  | exact _root_.polar_cone_matrix_nonpositive_cone_eq_transpose_nonnegative_dual_cone
  | exact _root_.polar_cone_matrix_nonpositive_cone_eq_transpose_nonnegative_dual_cone (A := A)
  | solve | apply _root_.polar_cone_matrix_nonpositive_cone_eq_transpose_nonnegative_dual_cone <;> assumption

#print axioms recovered_7

theorem recovered_8
    (A : Matrix (Fin m) (Fin n) ℝ) :
    σ_ (matrix_nonpositive_cone A) = δ_(transpose_nonnegative_dual_cone A) := by
  first
  | exact _root_.support_function_eq_indicator_polar_cone
  | exact _root_.support_function_eq_indicator_polar_cone (A := A)
  | solve | apply _root_.support_function_eq_indicator_polar_cone <;> assumption

#print axioms recovered_8
end


end


end Recovery_F_9973cac854a0c28093d5eb01
