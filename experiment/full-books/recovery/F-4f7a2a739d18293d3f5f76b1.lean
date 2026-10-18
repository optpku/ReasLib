import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap07.Theorem_7_5
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_4f7a2a739d18293d3f5f76b1










                                                                               

open InnerProductSpace
open scoped Matrix Function

noncomputable section

section

variable {m n : ℕ}

local notation "𝕄" => Matrix (Fin m) (Fin n) ℝ

                                                                         

local instance recovered_0 : NormedAddCommGroup 𝕄 :=
  Matrix.frobeniusNormedAddCommGroup

                                                                   

example : @recovered_0 = @_root_.instTheorem75NormedAddCommGroupMatrix := rfl
#print axioms recovered_0

local instance recovered_1 : NormedSpace ℝ 𝕄 :=
  Matrix.frobeniusNormedSpace

                                                                                  

example : @recovered_1 = @_root_.instTheorem75NormedSpaceMatrix := rfl
#print axioms recovered_1

local instance recovered_2 : InnerProductSpace ℝ 𝕄 :=
  Matrix.frobeniusInnerProductSpace

                                                                                              
                        

example : @recovered_2 = @_root_.instTheorem75InnerProductSpaceMatrix := rfl
#print axioms recovered_2

def recovered_3 (x : Fin (min m n) → ℝ) : 𝕄 :=
  fun i j ↦
    if h : i.1 = j.1 then
      x ⟨i.1, Nat.lt_min.mpr ⟨i.2, h ▸ j.2⟩⟩
    else 0

                                                                                                 
                                                                   

example : @recovered_3 = @_root_.rectangularDiagonalProfile := rfl
#print axioms recovered_3

theorem recovered_4 (x : Fin (min m n) → ℝ) (i : Fin m) (j : Fin n) :
    rectangularDiagonalProfile x i j =
      if h : i.1 = j.1 then
        x ⟨i.1, Nat.lt_min.mpr ⟨i.2, h ▸ j.2⟩⟩
      else 0 := by
  first
  | exact _root_.rectangularDiagonalProfile_apply
  | exact _root_.rectangularDiagonalProfile_apply (x := x) (i := i) (j := j)
  | solve | apply _root_.rectangularDiagonalProfile_apply <;> assumption

#print axioms recovered_4

def recovered_5
    (U : Matrix.orthogonalGroup (Fin m) ℝ) (V : Matrix.orthogonalGroup (Fin n) ℝ) :
    (Fin (min m n) → ℝ) → 𝕄 :=
  fun x ↦
    (U : Matrix (Fin m) (Fin m) ℝ) * rectangularDiagonalProfile x *
      ((V : Matrix (Fin n) (Fin n) ℝ)ᵀ)

                                                                                                
                                                          

example : @recovered_5 = @_root_.orthogonalRectangularDiagonalProfileMap := rfl
#print axioms recovered_5

@[simp] theorem recovered_6
    (U : Matrix.orthogonalGroup (Fin m) ℝ) (V : Matrix.orthogonalGroup (Fin n) ℝ)
    (x : Fin (min m n) → ℝ) :
    orthogonalRectangularDiagonalProfileMap U V x =
      (U : Matrix (Fin m) (Fin m) ℝ) * rectangularDiagonalProfile x *
        ((V : Matrix (Fin n) (Fin n) ℝ)ᵀ) := by
  first
  | exact _root_.orthogonalRectangularDiagonalProfileMap_apply
  | exact _root_.orthogonalRectangularDiagonalProfileMap_apply (U := U) (V := V) (x := x)
  | solve | apply _root_.orthogonalRectangularDiagonalProfileMap_apply <;> assumption

#print axioms recovered_6

theorem recovered_7
    (x : Fin (min m n) → ℝ) :
    (rectangularDiagonalProfile x)ᴴ * rectangularDiagonalProfile x =
      Matrix.diagonal
        (fun j : Fin n ↦ if h : j.1 < min m n then x ⟨j.1, h⟩ ^ 2 else 0) := by
  first
  | exact _root_.rectangularDiagonalProfile_conjTranspose_mul_eq_squared_tail
  | exact _root_.rectangularDiagonalProfile_conjTranspose_mul_eq_squared_tail (x := x)
  | solve | apply _root_.rectangularDiagonalProfile_conjTranspose_mul_eq_squared_tail <;> assumption

#print axioms recovered_7

theorem recovered_8 (x : Fin (min m n) → ℝ)
    (hx_nonneg : ∀ i, 0 ≤ x i) (hx_antitone : Antitone x) :
    Antitone (fun j : Fin n ↦ if h : j.1 < min m n then x ⟨j.1, h⟩ ^ 2 else 0) := by
  first
  | exact _root_.squared_tail_antitone_rectangularProfile
  | exact _root_.squared_tail_antitone_rectangularProfile (x := x) (hx_nonneg := hx_nonneg) (hx_antitone := hx_antitone)
  | solve | apply _root_.squared_tail_antitone_rectangularProfile <;> assumption

#print axioms recovered_8

theorem recovered_9
    (y : Fin n → ℝ) (hy : Antitone y) :
    let A : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal y
    let hA : A.IsHermitian := by simp [A]
    hA.eigenvalues₀ = fun j : Fin (Fintype.card (Fin n)) ↦ y (Fin.cast (by simp) j) := by
  first
  | exact _root_.diagonal_eigenvalues_zero_indexed_eq_rectangularProfile
  | exact _root_.diagonal_eigenvalues_zero_indexed_eq_rectangularProfile (y := y) (hy := hy)
  | solve | apply _root_.diagonal_eigenvalues_zero_indexed_eq_rectangularProfile <;> assumption

#print axioms recovered_9

theorem recovered_10
    (x : Fin (min m n) → ℝ) (hx_nonneg : ∀ i, 0 ≤ x i) (hx_antitone : Antitone x) :
    singular_value_function (rectangularDiagonalProfile x) = x := by
  first
  | exact _root_.singular_value_function_rectangularDiagonalProfile_eq_of_nonneg_antitone
  | exact _root_.singular_value_function_rectangularDiagonalProfile_eq_of_nonneg_antitone (x := x) (hx_nonneg := hx_nonneg) (hx_antitone := hx_antitone)
  | solve | apply _root_.singular_value_function_rectangularDiagonalProfile_eq_of_nonneg_antitone <;> assumption

#print axioms recovered_10

lemma recovered_11
    (x : Fin (min m n) → ℝ) :
    Function.descendingRearrangement x = descendingRearrangement x := by
  first
  | exact _root_.function_descendingRearrangement_eq_descendingRearrangement
  | exact _root_.function_descendingRearrangement_eq_descendingRearrangement (x := x)
  | solve | apply _root_.function_descendingRearrangement_eq_descendingRearrangement <;> assumption

#print axioms recovered_11

lemma recovered_12 (x : Fin (min m n) → ℝ) :
    Antitone (Function.descendingRearrangement x) := by
  first
  | exact _root_.antitone_function_descendingRearrangement
  | exact _root_.antitone_function_descendingRearrangement (x := x)
  | solve | apply _root_.antitone_function_descendingRearrangement <;> assumption

#print axioms recovered_12

lemma recovered_13
    (x y : Fin (min m n) → ℝ) (hy : Antitone y) :
    dotProduct x y ≤ dotProduct (Function.descendingRearrangement x) y := by
  first
  | exact _root_.dotProduct_le_dotProduct_function_descendingRearrangement
  | exact _root_.dotProduct_le_dotProduct_function_descendingRearrangement (x := x) (y := y) (hy := hy)
  | solve | apply _root_.dotProduct_le_dotProduct_function_descendingRearrangement <;> assumption

#print axioms recovered_13

lemma recovered_14 (A B : 𝕄) :
    ⟪A, B⟫_ℝ = ∑ i, ∑ j, A i j * B i j := by
  first
  | exact _root_.matrix_inner_eq_sum_mul_rectangular
  | exact _root_.matrix_inner_eq_sum_mul_rectangular (A := A) (B := B)
  | solve | apply _root_.matrix_inner_eq_sum_mul_rectangular <;> assumption

#print axioms recovered_14

lemma recovered_15 (X Y : 𝕄) :
    ((↑(toDualMap ℝ 𝕄 Y) : Module.Dual ℝ 𝕄) X) = Matrix.trace (Xᵀ * Y) := by
  first
  | exact _root_.toDualMap_apply_eq_trace_transpose_mul
  | exact _root_.toDualMap_apply_eq_trace_transpose_mul (X := X) (Y := Y)
  | solve | apply _root_.toDualMap_apply_eq_trace_transpose_mul <;> assumption

#print axioms recovered_15

lemma recovered_16
    (Y : 𝕄) :
    singular_value_diagonal_matrix Y = rectangularDiagonalProfile (singular_value_function Y) := by
  first
  | exact _root_.singular_value_diagonal_matrix_eq
  | exact _root_.singular_value_diagonal_matrix_eq (Y := Y)
  | solve | apply _root_.singular_value_diagonal_matrix_eq <;> assumption

#print axioms recovered_16

lemma recovered_17
    (Y : 𝕄) :
    ∃ U : Matrix.orthogonalGroup (Fin m) ℝ,
      ∃ V : Matrix.orthogonalGroup (Fin n) ℝ,
        Y = orthogonalRectangularDiagonalProfileMap U V (singular_value_function Y) := by
  first
  | exact _root_.exists_orthogonal_rectangular_diagonalization
  | exact _root_.exists_orthogonal_rectangular_diagonalization (Y := Y)
  | solve | apply _root_.exists_orthogonal_rectangular_diagonalization <;> assumption

#print axioms recovered_17

lemma recovered_18
    (U : Matrix.orthogonalGroup (Fin m) ℝ) (V : Matrix.orthogonalGroup (Fin n) ℝ)
    (x : Fin (min m n) → ℝ) (hx_nonneg : ∀ i, 0 ≤ x i) (hx_antitone : Antitone x) :
    singular_value_function (orthogonalRectangularDiagonalProfileMap U V x) = x := by
  first
  | exact _root_.singular_value_function_orthogonalRectangularDiagonalProfileMap_eq
  | exact _root_.singular_value_function_orthogonalRectangularDiagonalProfileMap_eq (U := U) (V := V) (x := x) (hx_nonneg := hx_nonneg) (hx_antitone := hx_antitone)
  | solve | apply _root_.singular_value_function_orthogonalRectangularDiagonalProfileMap_eq <;> assumption

#print axioms recovered_18

lemma recovered_19
    (U : Matrix.orthogonalGroup (Fin m) ℝ) (V : Matrix.orthogonalGroup (Fin n) ℝ) (Y : 𝕄)
    (hY : Y = orthogonalRectangularDiagonalProfileMap U V (singular_value_function Y))
    (x : Fin (min m n) → ℝ) (hx_nonneg : ∀ i, 0 ≤ x i) (hx_antitone : Antitone x) :
    Matrix.trace ((orthogonalRectangularDiagonalProfileMap U V x)ᵀ * Y) =
      dotProduct x (singular_value_function Y) := by
  first
  | exact _root_.trace_profileMap_transpose_mul_eq_dotProduct
  | exact _root_.trace_profileMap_transpose_mul_eq_dotProduct (U := U) (V := V) (Y := Y) (hY := hY) (x := x) (hx_nonneg := hx_nonneg) (hx_antitone := hx_antitone)
  | solve | apply _root_.trace_profileMap_transpose_mul_eq_dotProduct <;> assumption

#print axioms recovered_19

theorem recovered_20
    (f : (Fin (min m n) → ℝ) → EReal) (hf : Function.IsAbsolutelyPermutationSymmetric f) :
    (fun Y : 𝕄 ↦ conjugate_function (f ∘ singular_value_function) ↑(toDualMap ℝ 𝕄 Y)) =
      fun Y : 𝕄 ↦
        conjugate_function f
          (dotProductEquiv ℝ (Fin (min m n)) (singular_value_function Y)) := by
  first
  | exact _root_.matrix_spectral_conjugate_formula
  | exact _root_.matrix_spectral_conjugate_formula (f := f) (hf := hf)
  | solve | apply _root_.matrix_spectral_conjugate_formula <;> assumption

#print axioms recovered_20
end


end


end Recovery_F_4f7a2a739d18293d3f5f76b1
