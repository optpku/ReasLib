import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap07.Theorem_7_4
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_c2c8f13716c2782e4e7b4be6

open Lean Elab Term in
elab "recoveryPrivate% " key:str : term => do
  let env ← getEnv
  let requested := key.getString
  let some (name, _) := env.constants.toList.find? (fun (name, _) => name.toString == requested)
    | throwError "Private proof was not found"
  Lean.Meta.mkConstWithFreshMVarLevels name









-- Declarations for this item will be appended below by the statement pipeline.

open Matrix
open scoped Matrix

noncomputable section

section

variable {m n : ℕ}

/-  The rectangular diagonal matrix whose diagonal entries are the ordered singular values of a
real `m × n` matrix. -/

def recovered_0 (X : Matrix (Fin m) (Fin n) ℝ) :
    Matrix (Fin m) (Fin n) ℝ :=
  fun i j ↦
    if h : i.1 = j.1 then
      singular_value_function X ⟨i.1, Nat.lt_min.mpr ⟨i.2, h ▸ j.2⟩⟩
    else 0

-- Proof sketch: unfold `singular_value_diagonal_matrix`; its `(i,j)` entry is the corresponding
-- singular value when the row and column indices agree, and `0` otherwise.
/-  The entries of `singular_value_diagonal_matrix X` are the ordered singular values of `X` on the
common diagonal and `0` away from that diagonal. -/

example : @recovered_0 = @_root_.singular_value_diagonal_matrix := rfl
#print axioms recovered_0

theorem recovered_1 (X : Matrix (Fin m) (Fin n) ℝ) (i : Fin m)
    (j : Fin n) :
    singular_value_diagonal_matrix X i j =
      if h : i.1 = j.1 then
        singular_value_function X ⟨i.1, Nat.lt_min.mpr ⟨i.2, h ▸ j.2⟩⟩
      else 0 := by
  first
  | exact _root_.singular_value_diagonal_matrix_apply
  | exact _root_.singular_value_diagonal_matrix_apply (X := X) (i := i) (j := j)
  | solve | apply _root_.singular_value_diagonal_matrix_apply <;> assumption

#print axioms recovered_1

def recovered_2
    (X Y : Matrix (Fin m) (Fin n) ℝ) : Prop :=
  ∃ U : Matrix.orthogonalGroup (Fin m) ℝ,
    ∃ V : Matrix.orthogonalGroup (Fin n) ℝ,
      X = (U : Matrix (Fin m) (Fin m) ℝ) * singular_value_diagonal_matrix X *
            ((V : Matrix (Fin n) (Fin n) ℝ)ᵀ) ∧
        Y = (U : Matrix (Fin m) (Fin m) ℝ) * singular_value_diagonal_matrix Y *
            ((V : Matrix (Fin n) (Fin n) ℝ)ᵀ)

/-  Helper for Theorem 7.4: the block symmetric dilation of a rectangular matrix, indexed on
`Fin m ⊕ Fin n`, is the usual off-diagonal block matrix `[[0, X], [Xᵀ, 0]]`. -/

example : @recovered_2 = @_root_.has_simultaneous_nonincreasing_singular_value_decomposition := rfl
#print axioms recovered_2

def recovered_3 (X : Matrix (Fin m) (Fin n) ℝ) :
    Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ :=
  Matrix.fromBlocks 0 X Xᵀ 0

/-  Helper for Theorem 7.4: the symmetric dilation reindexed onto `Fin (m + n)` so that the
earlier Fan inequalities on `Fin n` can be applied directly. -/

example : @recovered_3 = @_root_.block_symmetric_dilation := rfl
#print axioms recovered_3

def recovered_4 (X : Matrix (Fin m) (Fin n) ℝ) :
    Matrix (Fin (m + n)) (Fin (m + n)) ℝ :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv (block_symmetric_dilation X)

/-  Helper for Theorem 7.4: reindexing a square matrix along an equivalence preserves its trace. -/

example : @recovered_4 = @_root_.symmetric_dilation := rfl
#print axioms recovered_4

lemma recovered_5
    {α β R : Type*} [Fintype α] [Fintype β] [AddCommMonoid R]
    (e : α ≃ β) (M : Matrix α α R) :
    Matrix.trace (Matrix.reindex e e M) = Matrix.trace M := by
  first
  | exact _root_.trace_reindex
  | exact _root_.trace_reindex (α := α) (β := β) (R := R) (e := e) (M := M)
  | solve | apply _root_.trace_reindex <;> assumption

#print axioms recovered_5

lemma recovered_6 (X : Matrix (Fin m) (Fin n) ℝ) :
    (block_symmetric_dilation X).IsSymm := by
  first
  | exact _root_.block_symmetric_dilation_isSymm
  | exact _root_.block_symmetric_dilation_isSymm (X := X)
  | solve | apply _root_.block_symmetric_dilation_isSymm <;> assumption

#print axioms recovered_6

lemma recovered_7 (X : Matrix (Fin m) (Fin n) ℝ) :
    (symmetric_dilation X).IsSymm := by
  first
  | exact _root_.symmetric_dilation_isSymm
  | exact _root_.symmetric_dilation_isSymm (X := X)
  | solve | apply _root_.symmetric_dilation_isSymm <;> assumption

#print axioms recovered_7

lemma recovered_8 (X : Matrix (Fin m) (Fin n) ℝ) :
    symmetric_dilation X ∈ symmetricMatrices (m + n) := by
  first
  | exact _root_.symmetric_dilation_mem_symmetricMatrices
  | exact _root_.symmetric_dilation_mem_symmetricMatrices (X := X)
  | solve | apply _root_.symmetric_dilation_mem_symmetricMatrices <;> assumption

#print axioms recovered_8

def recovered_9 (X : Matrix (Fin m) (Fin n) ℝ) :
    symmetricMatrices (m + n) :=
  ⟨symmetric_dilation X, symmetric_dilation_mem_symmetricMatrices X⟩

/-  Helper for Theorem 7.4: on the block index set, multiplying two symmetric dilations isolates
`X * Yᵀ` and `Xᵀ * Y` on the diagonal blocks. -/

example : @recovered_9 = @_root_.symmetric_dilation_symmetricMatrix := rfl
#print axioms recovered_9

lemma recovered_10 (X Y : Matrix (Fin m) (Fin n) ℝ) :
    block_symmetric_dilation X * block_symmetric_dilation Y =
      Matrix.fromBlocks (X * Yᵀ) 0 0 (Xᵀ * Y) := by
  first
  | exact _root_.block_symmetric_dilation_mul
  | exact _root_.block_symmetric_dilation_mul (X := X) (Y := Y)
  | solve | apply _root_.block_symmetric_dilation_mul <;> assumption

#print axioms recovered_10

lemma recovered_11
    (X Y : Matrix (Fin m) (Fin n) ℝ) :
    Matrix.trace (symmetric_dilation X * symmetric_dilation Y) =
      2 * Matrix.trace (Xᵀ * Y) := by
  first
  | exact _root_.symmetric_dilation_trace_mul_eq_two_trace_transpose_mul
  | exact _root_.symmetric_dilation_trace_mul_eq_two_trace_transpose_mul (X := X) (Y := Y)
  | solve | apply _root_.symmetric_dilation_trace_mul_eq_two_trace_transpose_mul <;> assumption

#print axioms recovered_11

lemma recovered_12
    (X Y : Matrix (Fin m) (Fin n) ℝ) :
    (singular_value_diagonal_matrix X)ᵀ * singular_value_diagonal_matrix Y =
      Matrix.diagonal
        (fun j : Fin n ↦
          if h : j.1 < min m n then
            singular_value_function X ⟨j.1, h⟩ * singular_value_function Y ⟨j.1, h⟩
          else 0) := by
  first
  | exact _root_.singular_value_diagonal_matrix_transpose_mul
  | exact _root_.singular_value_diagonal_matrix_transpose_mul (X := X) (Y := Y)
  | solve | apply _root_.singular_value_diagonal_matrix_transpose_mul <;> assumption

#print axioms recovered_12

lemma recovered_13
    (X Y : Matrix (Fin m) (Fin n) ℝ) :
    Matrix.trace ((singular_value_diagonal_matrix X)ᵀ * singular_value_diagonal_matrix Y) =
      dotProduct (singular_value_function X) (singular_value_function Y) := by
  first
  | exact _root_.trace_singular_value_diagonal_matrix_transpose_mul
  | exact _root_.trace_singular_value_diagonal_matrix_transpose_mul (X := X) (Y := Y)
  | solve | apply _root_.trace_singular_value_diagonal_matrix_transpose_mul <;> assumption

#print axioms recovered_13

lemma recovered_14
    (X Y : Matrix (Fin m) (Fin n) ℝ)
    (hXY : has_simultaneous_nonincreasing_singular_value_decomposition X Y) :
    Matrix.trace (Xᵀ * Y) =
      dotProduct (singular_value_function X) (singular_value_function Y) := by
  first
  | exact _root_.trace_eq_dotProduct_of_simultaneous_svd
  | exact _root_.trace_eq_dotProduct_of_simultaneous_svd (X := X) (Y := Y) (hXY := hXY)
  | solve | apply _root_.trace_eq_dotProduct_of_simultaneous_svd <;> assumption

#print axioms recovered_14

lemma recovered_15 (i : Fin (m + n))
    (hi : m + n - min m n ≤ i.1) :
    m + n - 1 - i.1 < min m n := by
  first
  | exact _root_.signed_singular_value_profile_tailIndex_lt
  | exact _root_.signed_singular_value_profile_tailIndex_lt (i := i) (hi := hi)
  | solve | apply _root_.signed_singular_value_profile_tailIndex_lt <;> assumption

#print axioms recovered_15

def recovered_16 (i : Fin (m + n))
    (hi : m + n - min m n ≤ i.1) : Fin (min m n) :=
  ⟨m + n - 1 - i.1, signed_singular_value_profile_tailIndex_lt i hi⟩

/-  Helper for Theorem 7.4: the ordered signed singular-value profile attached to the symmetric
dilation of a rectangular matrix, consisting of the positive singular values, a zero middle block,
and the reversed negative singular values. -/

example : @recovered_16 = @_root_.signed_singular_value_profile_tailIndex := rfl
#print axioms recovered_16

def recovered_17 (X : Matrix (Fin m) (Fin n) ℝ) :
    Fin (m + n) → ℝ :=
  fun i ↦
    if hhead : i.1 < min m n then
      singular_value_function X ⟨i.1, hhead⟩
    else if htail : m + n - min m n ≤ i.1 then
      -singular_value_function X (signed_singular_value_profile_tailIndex i htail)
    else
      0

/-  Helper for Theorem 7.4: on the positive head block, the signed singular-value profile agrees
with the singular-value function. -/

example : @recovered_17 = @_root_.signed_singular_value_profile := rfl
#print axioms recovered_17

lemma recovered_18
    (X : Matrix (Fin m) (Fin n) ℝ) (i : Fin (m + n))
    (hi : i.1 < min m n) :
    signed_singular_value_profile X i = singular_value_function X ⟨i.1, hi⟩ := by
  first
  | exact _root_.signed_singular_value_profile_head
  | exact _root_.signed_singular_value_profile_head (X := X) (i := i) (hi := hi)
  | solve | apply _root_.signed_singular_value_profile_head <;> assumption

#print axioms recovered_18

lemma recovered_19
    (X : Matrix (Fin m) (Fin n) ℝ) (i : Fin (m + n))
    (hleft : min m n ≤ i.1) (hright : i.1 < m + n - min m n) :
    signed_singular_value_profile X i = 0 := by
  first
  | exact _root_.signed_singular_value_profile_middle
  | exact _root_.signed_singular_value_profile_middle (X := X) (i := i) (hleft := hleft) (hright := hright)
  | solve | apply _root_.signed_singular_value_profile_middle <;> assumption

#print axioms recovered_19

lemma recovered_20
    (X : Matrix (Fin m) (Fin n) ℝ) (i : Fin (m + n))
    (hi : m + n - min m n ≤ i.1) :
    signed_singular_value_profile X i =
      -singular_value_function X (signed_singular_value_profile_tailIndex i hi) := by
  first
  | exact _root_.signed_singular_value_profile_tail
  | exact _root_.signed_singular_value_profile_tail (X := X) (i := i) (hi := hi)
  | solve | apply _root_.signed_singular_value_profile_tail <;> assumption

#print axioms recovered_20

lemma recovered_21
    (X : Matrix (Fin m) (Fin n) ℝ) :
    Antitone (signed_singular_value_profile X) := by
  first
  | exact _root_.signed_singular_value_profile_antitone
  | exact _root_.signed_singular_value_profile_antitone (X := X)
  | solve | apply _root_.signed_singular_value_profile_antitone <;> assumption

#print axioms recovered_21

def recovered_22 :
    Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ :=
  Matrix.fromBlocks
    (1 : Matrix (Fin m) (Fin m) ℝ) 0 0
    (- (1 : Matrix (Fin n) (Fin n) ℝ))

/-  Helper for Theorem 7.4: the block-sign involution reindexed to the `Fin (m + n)` dilation
coordinates. -/

example : @recovered_22 = @_root_.block_sign_sumMatrix := rfl
#print axioms recovered_22

def recovered_23 :
    Matrix (Fin (m + n)) (Fin (m + n)) ℝ :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv block_sign_sumMatrix

/-  Helper for Theorem 7.4: conjugating the block symmetric dilation by `diag(I,-I)` flips its
sign. -/

example : @recovered_23 = @_root_.block_sign_matrix := rfl
#print axioms recovered_23

lemma recovered_24
    (X : Matrix (Fin m) (Fin n) ℝ) :
    block_sign_sumMatrix * block_symmetric_dilation X * block_sign_sumMatrixᵀ =
      - block_symmetric_dilation X := by
  first
  | exact _root_.block_sign_conjugate_block_symmetric_dilation_eq_neg
  | exact _root_.block_sign_conjugate_block_symmetric_dilation_eq_neg (X := X)
  | solve | apply _root_.block_sign_conjugate_block_symmetric_dilation_eq_neg <;> assumption

#print axioms recovered_24

lemma recovered_25
    (X : Matrix (Fin m) (Fin n) ℝ) :
    block_sign_matrix * symmetric_dilation X * block_sign_matrixᵀ =
      - symmetric_dilation X := by
  first
  | exact _root_.block_sign_conjugate_symmetric_dilation_eq_neg
  | exact _root_.block_sign_conjugate_symmetric_dilation_eq_neg (X := X)
  | solve | apply _root_.block_sign_conjugate_symmetric_dilation_eq_neg <;> assumption

#print axioms recovered_25

private lemma recovered_26 {k : ℕ}
    (U A : Matrix (Fin k) (Fin k) ℝ) (hU : Uᵀ * U = 1) :
    Matrix.charpoly (U * A * Uᵀ) = Matrix.charpoly A := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap07.Theorem_7_4.0.orthogonal_conjugate_charpoly")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap07.Theorem_7_4.0.orthogonal_conjugate_charpoly") (k := k) (U := U) (A := A) (hU := hU)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap07.Theorem_7_4.0.orthogonal_conjugate_charpoly") <;> assumption

#print axioms recovered_26

lemma recovered_27 {k : ℕ}
    (A B : symmetricMatrices k)
    (hchar :
      Matrix.charpoly ((A : symmetricMatrices k) : Matrix (Fin k) (Fin k) ℝ) =
        Matrix.charpoly ((B : symmetricMatrices k) : Matrix (Fin k) (Fin k) ℝ)) :
    symmetric_eigenvalue_function A = symmetric_eigenvalue_function B := by
  first
  | exact _root_.symmetric_eigenvalue_function_eq_of_charpoly_eq
  | exact _root_.symmetric_eigenvalue_function_eq_of_charpoly_eq (k := k) (A := A) (B := B) (hchar := hchar)
  | solve | apply _root_.symmetric_eigenvalue_function_eq_of_charpoly_eq <;> assumption

#print axioms recovered_27

lemma recovered_28 {k : ℕ}
    (A B : symmetricMatrices k) (U : Matrix (Fin k) (Fin k) ℝ)
    (hU : Uᵀ * U = 1)
    (hB :
      ((B : symmetricMatrices k) : Matrix (Fin k) (Fin k) ℝ) =
        U * (((A : symmetricMatrices k) : Matrix (Fin k) (Fin k) ℝ)) * Uᵀ) :
    symmetric_eigenvalue_function B = symmetric_eigenvalue_function A := by
  first
  | exact _root_.symmetric_eigenvalue_function_eq_of_orthogonal_conjugate
  | exact _root_.symmetric_eigenvalue_function_eq_of_orthogonal_conjugate (k := k) (A := A) (B := B) (U := U) (hU := hU) (hB := hB)
  | solve | apply _root_.symmetric_eigenvalue_function_eq_of_orthogonal_conjugate <;> assumption

#print axioms recovered_28

def recovered_29 {k : ℕ} (x : Fin k → ℝ) : Fin k → ℝ :=
  fun i ↦ -x i.rev

/-  Helper for Theorem 7.4: reversing an antitone finite vector and negating it preserves
antitonicity. -/

example : @recovered_29 = @_root_.reverse_neg := rfl
#print axioms recovered_29

lemma recovered_30 {k : ℕ} (x : Fin k → ℝ) (hx : Antitone x) :
    Antitone (reverse_neg x) := by
  first
  | exact _root_.reverse_neg_antitone
  | exact _root_.reverse_neg_antitone (k := k) (x := x) (hx := hx)
  | solve | apply _root_.reverse_neg_antitone <;> assumption

#print axioms recovered_30

lemma recovered_31 {k : ℕ}
    (A : symmetricMatrices k) :
    symmetric_eigenvalue_function
        ⟨-((A : symmetricMatrices k) : Matrix (Fin k) (Fin k) ℝ), by
          have hA :
              (((A : symmetricMatrices k) : Matrix (Fin k) (Fin k) ℝ))ᵀ =
                ((A : symmetricMatrices k) : Matrix (Fin k) (Fin k) ℝ) :=
            mem_symmetricMatrices_iff.mp A.property
          simpa [mem_symmetricMatrices_iff, Matrix.IsSymm] using congrArg Neg.neg hA⟩ =
      reverse_neg (symmetric_eigenvalue_function A) := by
  first
  | exact _root_.symmetric_eigenvalue_function_neg_eq_reverse_neg
  | exact _root_.symmetric_eigenvalue_function_neg_eq_reverse_neg (k := k) (A := A)
  | solve | apply _root_.symmetric_eigenvalue_function_neg_eq_reverse_neg <;> assumption

#print axioms recovered_31

lemma recovered_32 :
    block_sign_matrixᵀ * block_sign_matrix =
      (1 : Matrix (Fin (m + n)) (Fin (m + n)) ℝ) := by
  first
  | exact _root_.block_sign_matrix_transpose_mul_self
  | solve | apply _root_.block_sign_matrix_transpose_mul_self <;> assumption

#print axioms recovered_32

lemma recovered_33
    (X : Matrix (Fin m) (Fin n) ℝ) :
    symmetric_eigenvalue_function (symmetric_dilation_symmetricMatrix X) =
      reverse_neg (symmetric_eigenvalue_function (symmetric_dilation_symmetricMatrix X)) := by
  first
  | exact _root_.symmetric_dilation_spectrum_eq_reverse_neg
  | exact _root_.symmetric_dilation_spectrum_eq_reverse_neg (X := X)
  | solve | apply _root_.symmetric_dilation_spectrum_eq_reverse_neg <;> assumption

#print axioms recovered_33

private lemma recovered_34
    (X : Matrix (Fin m) (Fin n) ℝ) :
    (∑ i : Fin (min m n), X.toEuclideanLin.singularValues i ^ (2 : ℕ)) =
      Matrix.trace (Xᵀ * X) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap07.Theorem_7_4.0.sum_sq_singular_values_eq_trace_transpose_mul")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap07.Theorem_7_4.0.sum_sq_singular_values_eq_trace_transpose_mul") (X := X)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap07.Theorem_7_4.0.sum_sq_singular_values_eq_trace_transpose_mul") <;> assumption

#print axioms recovered_34

lemma recovered_35
    (X : Matrix (Fin m) (Fin n) ℝ) :
    Matrix.trace (Xᵀ * X) =
      dotProduct (singular_value_function X) (singular_value_function X) := by
  first
  | exact _root_.trace_transpose_mul_eq_dotProduct_singular_value_function
  | exact _root_.trace_transpose_mul_eq_dotProduct_singular_value_function (X := X)
  | solve | apply _root_.trace_transpose_mul_eq_dotProduct_singular_value_function <;> assumption

#print axioms recovered_35

lemma recovered_36
    (X : Matrix (Fin m) (Fin n) ℝ) :
    Matrix.trace (symmetric_dilation X * symmetric_dilation X) =
      dotProduct
        (symmetric_eigenvalue_function (symmetric_dilation_symmetricMatrix X))
        (symmetric_eigenvalue_function (symmetric_dilation_symmetricMatrix X)) := by
  first
  | exact _root_.symmetric_dilation_trace_mul_self_eq_dotProduct_spectrum
  | exact _root_.symmetric_dilation_trace_mul_self_eq_dotProduct_spectrum (X := X)
  | solve | apply _root_.symmetric_dilation_trace_mul_self_eq_dotProduct_spectrum <;> assumption

#print axioms recovered_36

lemma recovered_37
    (X : Matrix (Fin m) (Fin n) ℝ) :
    dotProduct
        (symmetric_eigenvalue_function (symmetric_dilation_symmetricMatrix X))
        (symmetric_eigenvalue_function (symmetric_dilation_symmetricMatrix X)) =
      2 * dotProduct (singular_value_function X) (singular_value_function X) := by
  first
  | exact _root_.symmetric_dilation_dotProduct_spectrum_eq_two_dotProduct_singular_values
  | exact _root_.symmetric_dilation_dotProduct_spectrum_eq_two_dotProduct_singular_values (X := X)
  | solve | apply _root_.symmetric_dilation_dotProduct_spectrum_eq_two_dotProduct_singular_values <;> assumption

#print axioms recovered_37

lemma recovered_38
    (X : Matrix (Fin m) (Fin n) ℝ) (i : Fin (m + n)) (hi : i.1 < min m n) :
    0 ≤ symmetric_eigenvalue_function (symmetric_dilation_symmetricMatrix X) i := by
  first
  | exact _root_.symmetric_dilation_head_nonneg
  | exact _root_.symmetric_dilation_head_nonneg (X := X) (i := i) (hi := hi)
  | solve | apply _root_.symmetric_dilation_head_nonneg <;> assumption

#print axioms recovered_38

def recovered_39 (X : Matrix (Fin m) (Fin n) ℝ) : Fin n → ℝ :=
  fun j ↦
    if h : j.1 < min m n then
      singular_value_function X ⟨j.1, h⟩ ^ (2 : ℕ)
    else
      0

/-  Helper for Theorem 7.4: the squared Gram-spectrum profile is weakly decreasing. -/

example : @recovered_39 = @_root_.gram_square_profile := rfl
#print axioms recovered_39

lemma recovered_40
    (X : Matrix (Fin m) (Fin n) ℝ) :
    Antitone (gram_square_profile X) := by
  first
  | exact _root_.gram_square_profile_antitone
  | exact _root_.gram_square_profile_antitone (X := X)
  | solve | apply _root_.gram_square_profile_antitone <;> assumption

#print axioms recovered_40

lemma recovered_41
    (X : Matrix (Fin m) (Fin n) ℝ) :
    Matrix.charpoly (symmetric_dilation X * symmetric_dilation X) =
      Matrix.charpoly (X * Xᵀ) * Matrix.charpoly (Xᵀ * X) := by
  first
  | exact _root_.symmetric_dilation_square_charpoly_eq_block_charpoly
  | exact _root_.symmetric_dilation_square_charpoly_eq_block_charpoly (X := X)
  | solve | apply _root_.symmetric_dilation_square_charpoly_eq_block_charpoly <;> assumption

#print axioms recovered_41

lemma recovered_42
    (X : Matrix (Fin m) (Fin n) ℝ) :
    Matrix.charpoly (symmetric_dilation X * symmetric_dilation X) =
      if _hmn : m ≤ n then
        Polynomial.X ^ (n - m) * (Matrix.charpoly (X * Xᵀ)) ^ 2
      else
        Polynomial.X ^ (m - n) * (Matrix.charpoly (Xᵀ * X)) ^ 2 := by
  first
  | exact _root_.symmetric_dilation_square_charpoly_eq_small_gram_square
  | exact _root_.symmetric_dilation_square_charpoly_eq_small_gram_square (X := X)
  | solve | apply _root_.symmetric_dilation_square_charpoly_eq_small_gram_square <;> assumption

#print axioms recovered_42

lemma recovered_43
    (X : Matrix (Fin m) (Fin n) ℝ) :
    Xᵀ * X ∈ symmetricMatrices n := by
  first
  | exact _root_.transpose_mul_self_mem_symmetricMatrices
  | exact _root_.transpose_mul_self_mem_symmetricMatrices (X := X)
  | solve | apply _root_.transpose_mul_self_mem_symmetricMatrices <;> assumption

#print axioms recovered_43

def recovered_44
    (X : Matrix (Fin m) (Fin n) ℝ) : symmetricMatrices n :=
  ⟨Xᵀ * X, transpose_mul_self_mem_symmetricMatrices X⟩

/-  Helper for Theorem 7.4: the ordered spectrum of the Gram matrix `Xᵀ X` is the squared
singular-value profile followed by the forced zero tail. -/

example : @recovered_44 = @_root_.transpose_mul_self_symmetricMatrix := rfl
#print axioms recovered_44

lemma recovered_45
    (X : Matrix (Fin m) (Fin n) ℝ) :
    symmetric_eigenvalue_function (transpose_mul_self_symmetricMatrix X) =
      gram_square_profile X := by
  first
  | exact _root_.transpose_mul_self_symmetric_eigenvalue_function_eq_gram_square_profile
  | exact _root_.transpose_mul_self_symmetric_eigenvalue_function_eq_gram_square_profile (X := X)
  | solve | apply _root_.transpose_mul_self_symmetric_eigenvalue_function_eq_gram_square_profile <;> assumption

#print axioms recovered_45

def recovered_46
    (X : Matrix (Fin m) (Fin n) ℝ) : Fin (m + n) → ℝ :=
  fun j ↦
    if h : j.1 < 2 * min m n then
      (singular_value_function X ⟨j.1 / 2, by
        omega⟩) ^ (2 : ℕ)
    else
      0

/-  Helper for Theorem 7.4: the duplicated square-spectrum profile of the symmetric dilation is
weakly decreasing. -/

example : @recovered_46 = @_root_.symmetric_dilation_square_profile := rfl
#print axioms recovered_46

lemma recovered_47
    (X : Matrix (Fin m) (Fin n) ℝ) :
    Antitone (symmetric_dilation_square_profile X) := by
  first
  | exact _root_.symmetric_dilation_square_profile_antitone
  | exact _root_.symmetric_dilation_square_profile_antitone (X := X)
  | solve | apply _root_.symmetric_dilation_square_profile_antitone <;> assumption

#print axioms recovered_47

lemma recovered_48
    (X : Matrix (Fin m) (Fin n) ℝ) :
    symmetric_dilation X * symmetric_dilation X ∈ symmetricMatrices (m + n) := by
  first
  | exact _root_.symmetric_dilation_square_mem_symmetricMatrices
  | exact _root_.symmetric_dilation_square_mem_symmetricMatrices (X := X)
  | solve | apply _root_.symmetric_dilation_square_mem_symmetricMatrices <;> assumption

#print axioms recovered_48

def recovered_49
    (X : Matrix (Fin m) (Fin n) ℝ) : symmetricMatrices (m + n) :=
  ⟨symmetric_dilation X * symmetric_dilation X, symmetric_dilation_square_mem_symmetricMatrices X⟩

/-  Helper for Theorem 7.4: pairing the indices `2 * i` and `2 * i + 1` in `range (2 * p)`
duplicates each factor exactly twice. -/

example : @recovered_49 = @_root_.symmetric_dilation_square_symmetricMatrix := rfl
#print axioms recovered_49

lemma recovered_50
    {α : Type*} [CommMonoid α] (p : ℕ) (f : ℕ → α) :
    Finset.prod (Finset.range (2 * p)) (fun j ↦ f (j / 2)) =
      Finset.prod (Finset.range p) (fun i ↦ (f i) ^ 2) := by
  first
  | exact _root_.duplicated_range_product_eq_square_product
  | exact _root_.duplicated_range_product_eq_square_product (α := α) (p := p) (f := f)
  | solve | apply _root_.duplicated_range_product_eq_square_product <;> assumption

#print axioms recovered_50

lemma recovered_51
    (X : Matrix (Fin m) (Fin n) ℝ) :
    Matrix.charpoly (Matrix.diagonal (symmetric_dilation_square_profile X)) =
      Polynomial.X ^ (m + n - 2 * min m n) *
        ∏ i : Fin (min m n),
          (Polynomial.X - Polynomial.C ((singular_value_function X i) ^ (2 : ℕ) : ℝ)) ^ 2 := by
  first
  | exact _root_.symmetric_dilation_square_profile_charpoly
  | exact _root_.symmetric_dilation_square_profile_charpoly (X := X)
  | solve | apply _root_.symmetric_dilation_square_profile_charpoly <;> assumption

#print axioms recovered_51

lemma recovered_52
    (X : Matrix (Fin m) (Fin n) ℝ) :
    Matrix.charpoly (Matrix.diagonal (gram_square_profile X)) =
      Polynomial.X ^ (n - min m n) *
        ∏ i : Fin (min m n),
          (Polynomial.X - Polynomial.C ((singular_value_function X i) ^ (2 : ℕ) : ℝ)) := by
  first
  | exact _root_.gram_square_profile_charpoly
  | exact _root_.gram_square_profile_charpoly (X := X)
  | solve | apply _root_.gram_square_profile_charpoly <;> assumption

#print axioms recovered_52

lemma recovered_53
    (X : Matrix (Fin m) (Fin n) ℝ) :
    Matrix.charpoly (Xᵀ * X) = Matrix.charpoly (Matrix.diagonal (gram_square_profile X)) := by
  first
  | exact _root_.transpose_mul_self_charpoly_eq_gram_square_profile_charpoly
  | exact _root_.transpose_mul_self_charpoly_eq_gram_square_profile_charpoly (X := X)
  | solve | apply _root_.transpose_mul_self_charpoly_eq_gram_square_profile_charpoly <;> assumption

#print axioms recovered_53

lemma recovered_54
    (X : Matrix (Fin m) (Fin n) ℝ) :
    symmetric_eigenvalue_function (symmetric_dilation_square_symmetricMatrix X) =
      symmetric_dilation_square_profile X := by
  first
  | exact _root_.symmetric_dilation_square_spectrum_eq_duplicated_square_profile
  | exact _root_.symmetric_dilation_square_spectrum_eq_duplicated_square_profile (X := X)
  | solve | apply _root_.symmetric_dilation_square_spectrum_eq_duplicated_square_profile <;> assumption

#print axioms recovered_54

lemma recovered_55
    (X : Matrix (Fin m) (Fin n) ℝ) (i : Fin (m + n))
    (hleft : min m n ≤ i.1) (hright : i.1 < m + n - min m n) :
    symmetric_eigenvalue_function (symmetric_dilation_symmetricMatrix X) i =
      -symmetric_eigenvalue_function (symmetric_dilation_symmetricMatrix X) i.rev := by
  first
  | exact _root_.symmetric_dilation_middle_eq_neg_rev_of_reverse_neg
  | exact _root_.symmetric_dilation_middle_eq_neg_rev_of_reverse_neg (X := X) (i := i) (hleft := hleft) (hright := hright)
  | solve | apply _root_.symmetric_dilation_middle_eq_neg_rev_of_reverse_neg <;> assumption

#print axioms recovered_55

def recovered_56
    (X : Matrix (Fin m) (Fin n) ℝ) : Fin (m + n) → ℝ :=
  fun j ↦
    if h : j.1 < 2 * min m n then
      (symmetric_eigenvalue_function (symmetric_dilation_symmetricMatrix X)
        ⟨j.1 / 2, by
          omega⟩) ^ (2 : ℕ)
    else
      0

/-  Helper for Theorem 7.4: the duplicated positive-head square profile built from the ordered
dilation spectrum is antitone. -/

example : @recovered_56 = @_root_.squared_dilation_head_square_profile := rfl
#print axioms recovered_56

lemma recovered_57
    (X : Matrix (Fin m) (Fin n) ℝ) :
    Antitone (squared_dilation_head_square_profile X) := by
  first
  | exact _root_.squared_dilation_head_square_profile_antitone
  | exact _root_.squared_dilation_head_square_profile_antitone (X := X)
  | solve | apply _root_.squared_dilation_head_square_profile_antitone <;> assumption

#print axioms recovered_57

def recovered_58
    (X : Matrix (Fin m) (Fin n) ℝ) : Fin (min m n) → ℝ :=
  fun i ↦
    (symmetric_eigenvalue_function (symmetric_dilation_symmetricMatrix X)
      ⟨i.1,
        lt_of_lt_of_le i.2
          (Nat.le_trans (Nat.min_le_left m n) (Nat.le_add_right m n))⟩) ^ (2 : ℕ)

/-  Helper for Theorem 7.4: the diagonal matrix built from the duplicated head-square profile has
the expected zero-tail times squared-head characteristic polynomial. -/

example : @recovered_58 = @_root_.dilation_head_square_profile := rfl
#print axioms recovered_58

lemma recovered_59
    (X : Matrix (Fin m) (Fin n) ℝ) :
    Matrix.charpoly (Matrix.diagonal (squared_dilation_head_square_profile X)) =
      Polynomial.X ^ (m + n - 2 * min m n) *
        (Matrix.charpoly (Matrix.diagonal (dilation_head_square_profile X))) ^ 2 := by
  first
  | exact _root_.squared_dilation_head_square_profile_charpoly
  | exact _root_.squared_dilation_head_square_profile_charpoly (X := X)
  | solve | apply _root_.squared_dilation_head_square_profile_charpoly <;> assumption

#print axioms recovered_59

lemma recovered_60
    (X : Matrix (Fin m) (Fin n) ℝ) :
    let A : symmetricMatrices (m + n) := symmetric_dilation_symmetricMatrix X
    let z : Fin (m + n) → ℝ := fun i ↦ (symmetric_eigenvalue_function A i) ^ (2 : ℕ)
    Matrix.charpoly (symmetric_dilation X * symmetric_dilation X) =
      Matrix.charpoly (Matrix.diagonal z) := by
  first
  | exact _root_.symmetric_dilation_square_charpoly_eq_squared_ordered_diagonal
  | exact _root_.symmetric_dilation_square_charpoly_eq_squared_ordered_diagonal (X := X)
  | solve | apply _root_.symmetric_dilation_square_charpoly_eq_squared_ordered_diagonal <;> assumption

#print axioms recovered_60

lemma recovered_61 {k : ℕ}
    (A : symmetricMatrices k) :
    (((A : symmetricMatrices k) : Matrix (Fin k) (Fin k) ℝ)).rank =
      (Matrix.diagonal (symmetric_eigenvalue_function A)).rank := by
  first
  | exact _root_.symmetric_rank_eq_diagonal_spectrum_rank
  | exact _root_.symmetric_rank_eq_diagonal_spectrum_rank (k := k) (A := A)
  | solve | apply _root_.symmetric_rank_eq_diagonal_spectrum_rank <;> assumption

#print axioms recovered_61

lemma recovered_62
    (X : Matrix (Fin m) (Fin n) ℝ) :
    (symmetric_dilation X * symmetric_dilation X).rank ≤ 2 * min m n := by
  first
  | exact _root_.symmetric_dilation_square_rank_le_twice_min
  | exact _root_.symmetric_dilation_square_rank_le_twice_min (X := X)
  | solve | apply _root_.symmetric_dilation_square_rank_le_twice_min <;> assumption

#print axioms recovered_62

lemma recovered_63
    (X : Matrix (Fin m) (Fin n) ℝ) (i : Fin (m + n))
    (hleft : min m n ≤ i.1)
    (hpos : 0 < symmetric_eigenvalue_function (symmetric_dilation_symmetricMatrix X) i) :
    2 * (i.1 + 1) ≤
      ((symmetric_dilation : Matrix (Fin m) (Fin n) ℝ →
          Matrix (Fin (m + n)) (Fin (m + n)) ℝ) X).rank := by
  first
  | exact _root_.positive_middle_symmetric_dilation_rank_lower_bound
  | exact _root_.positive_middle_symmetric_dilation_rank_lower_bound (X := X) (i := i) (hleft := hleft) (hpos := hpos)
  | solve | apply _root_.positive_middle_symmetric_dilation_rank_lower_bound <;> assumption

#print axioms recovered_63

lemma recovered_64
    (X : Matrix (Fin m) (Fin n) ℝ) (i : Fin (m + n))
    (hleft : min m n ≤ i.1) (hright : i.1 < m + n - min m n) :
    symmetric_eigenvalue_function (symmetric_dilation_symmetricMatrix X) i = 0 := by
  first
  | exact _root_.symmetric_dilation_middle_eq_zero_of_rank_bound
  | exact _root_.symmetric_dilation_middle_eq_zero_of_rank_bound (X := X) (i := i) (hleft := hleft) (hright := hright)
  | solve | apply _root_.symmetric_dilation_middle_eq_zero_of_rank_bound <;> assumption

#print axioms recovered_64

lemma recovered_65
    (X : Matrix (Fin m) (Fin n) ℝ) :
    let A : symmetricMatrices (m + n) := symmetric_dilation_symmetricMatrix X
    let z : Fin (m + n) → ℝ := fun i ↦ (symmetric_eigenvalue_function A i) ^ (2 : ℕ)
    let p : ℕ := min m n
    let f : ℕ → Polynomial ℝ := fun j ↦
      if hj : j < m + n then
        Polynomial.X - Polynomial.C (z ⟨j, hj⟩)
      else
        1
    Finset.prod (Finset.Ico (m + n - p) (m + n)) f =
      Matrix.charpoly (Matrix.diagonal (dilation_head_square_profile X)) := by
  first
  | exact _root_.ordered_squared_dilation_tail_product_reflects_head_square_profile
  | exact _root_.ordered_squared_dilation_tail_product_reflects_head_square_profile (X := X)
  | solve | apply _root_.ordered_squared_dilation_tail_product_reflects_head_square_profile <;> assumption

#print axioms recovered_65

lemma recovered_66
    (X : Matrix (Fin m) (Fin n) ℝ) :
    let A : symmetricMatrices (m + n) := symmetric_dilation_symmetricMatrix X
    let z : Fin (m + n) → ℝ := fun i ↦ (symmetric_eigenvalue_function A i) ^ (2 : ℕ)
    Matrix.charpoly (Matrix.diagonal z) =
      Matrix.charpoly (Matrix.diagonal (squared_dilation_head_square_profile X)) := by
  first
  | exact _root_.squared_dilation_charpoly_eq_head_square_profile
  | exact _root_.squared_dilation_charpoly_eq_head_square_profile (X := X)
  | solve | apply _root_.squared_dilation_charpoly_eq_head_square_profile <;> assumption

#print axioms recovered_66

lemma recovered_67
    (X : Matrix (Fin m) (Fin n) ℝ) :
    symmetric_eigenvalue_function (symmetric_dilation_square_symmetricMatrix X) =
      squared_dilation_head_square_profile X := by
  first
  | exact _root_.squared_dilation_ordered_spectrum_eq_duplicated_head_square_profile
  | exact _root_.squared_dilation_ordered_spectrum_eq_duplicated_head_square_profile (X := X)
  | solve | apply _root_.squared_dilation_ordered_spectrum_eq_duplicated_head_square_profile <;> assumption

#print axioms recovered_67

lemma recovered_68
    (X : Matrix (Fin m) (Fin n) ℝ) (i : Fin (min m n)) :
    (symmetric_eigenvalue_function (symmetric_dilation_symmetricMatrix X)
      ⟨i.1, by
        omega⟩) ^ (2 : ℕ) =
      (singular_value_function X i) ^ (2 : ℕ) := by
  first
  | exact _root_.symmetric_dilation_head_sq_eq_singular_value_sq
  | exact _root_.symmetric_dilation_head_sq_eq_singular_value_sq (X := X) (i := i)
  | solve | apply _root_.symmetric_dilation_head_sq_eq_singular_value_sq <;> assumption

#print axioms recovered_68

lemma recovered_69
    (X : Matrix (Fin m) (Fin n) ℝ) :
    let p : ℕ := min m n
    let x : Fin p → ℝ := fun i ↦
      (symmetric_eigenvalue_function (symmetric_dilation_symmetricMatrix X) ⟨i.1, by
        omega⟩) ^ (2 : ℕ)
    Matrix.charpoly (symmetric_dilation X * symmetric_dilation X) =
      Polynomial.X ^ (m + n - 2 * p) * (Matrix.charpoly (Matrix.diagonal x)) ^ 2 := by
  first
  | exact _root_.symmetric_dilation_square_charpoly_eq_head_square_profile
  | exact _root_.symmetric_dilation_square_charpoly_eq_head_square_profile (X := X)
  | solve | apply _root_.symmetric_dilation_square_charpoly_eq_head_square_profile <;> assumption

#print axioms recovered_69

lemma recovered_70
    (X : Matrix (Fin m) (Fin n) ℝ) (i : Fin (m + n)) (hi : i.1 < min m n) :
    symmetric_eigenvalue_function (symmetric_dilation_symmetricMatrix X) i =
      singular_value_function X ⟨i.1, hi⟩ := by
  first
  | exact _root_.symmetric_dilation_head_eq_singular_value
  | exact _root_.symmetric_dilation_head_eq_singular_value (X := X) (i := i) (hi := hi)
  | solve | apply _root_.symmetric_dilation_head_eq_singular_value <;> assumption

#print axioms recovered_70

lemma recovered_71
    (X : Matrix (Fin m) (Fin n) ℝ) (i : Fin (m + n))
    (hleft : min m n ≤ i.1) (hright : i.1 < m + n - min m n) :
    symmetric_eigenvalue_function (symmetric_dilation_symmetricMatrix X) i = 0 := by
  first
  | exact _root_.symmetric_dilation_middle_eq_zero
  | exact _root_.symmetric_dilation_middle_eq_zero (X := X) (i := i) (hleft := hleft) (hright := hright)
  | solve | apply _root_.symmetric_dilation_middle_eq_zero <;> assumption

#print axioms recovered_71

lemma recovered_72
    (X : Matrix (Fin m) (Fin n) ℝ) (i : Fin (m + n))
    (hi : m + n - min m n ≤ i.1) :
    symmetric_eigenvalue_function (symmetric_dilation_symmetricMatrix X) i =
      -singular_value_function X (signed_singular_value_profile_tailIndex i hi) := by
  first
  | exact _root_.symmetric_dilation_tail_eq_neg_singular_value
  | exact _root_.symmetric_dilation_tail_eq_neg_singular_value (X := X) (i := i) (hi := hi)
  | solve | apply _root_.symmetric_dilation_tail_eq_neg_singular_value <;> assumption

#print axioms recovered_72

lemma recovered_73
    (X : Matrix (Fin m) (Fin n) ℝ) :
    symmetric_eigenvalue_function (symmetric_dilation_symmetricMatrix X) =
      signed_singular_value_profile X := by
  first
  | exact _root_.symmetric_dilation_spectrum_eq_signed_singular_value_profile
  | exact _root_.symmetric_dilation_spectrum_eq_signed_singular_value_profile (X := X)
  | solve | apply _root_.symmetric_dilation_spectrum_eq_signed_singular_value_profile <;> assumption

#print axioms recovered_73

lemma recovered_74
    (X Y : Matrix (Fin m) (Fin n) ℝ) :
    dotProduct (signed_singular_value_profile X) (signed_singular_value_profile Y) =
      2 * dotProduct (singular_value_function X) (singular_value_function Y) := by
  first
  | exact _root_.dotProduct_signed_singular_profile_eq_two_dotProduct_singular_values
  | exact _root_.dotProduct_signed_singular_profile_eq_two_dotProduct_singular_values (X := X) (Y := Y)
  | solve | apply _root_.dotProduct_signed_singular_profile_eq_two_dotProduct_singular_values <;> assumption

#print axioms recovered_74

lemma recovered_75
    (X Y : Matrix (Fin m) (Fin n) ℝ)
    (hEq :
      Matrix.trace
          (((symmetric_dilation_symmetricMatrix X : symmetricMatrices (m + n)) :
              Matrix (Fin (m + n)) (Fin (m + n)) ℝ) *
            ((symmetric_dilation_symmetricMatrix Y : symmetricMatrices (m + n)) :
              Matrix (Fin (m + n)) (Fin (m + n)) ℝ)) =
        dotProduct
          (symmetric_eigenvalue_function (symmetric_dilation_symmetricMatrix X))
          (symmetric_eigenvalue_function (symmetric_dilation_symmetricMatrix Y))) :
    ∃ Q : Matrix.orthogonalGroup (Fin (m + n)) ℝ,
      (symmetric_dilation X : Matrix (Fin (m + n)) (Fin (m + n)) ℝ) =
        (Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ) *
          Matrix.diagonal (signed_singular_value_profile X) *
          ((Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ)ᵀ) ∧
      (symmetric_dilation Y : Matrix (Fin (m + n)) (Fin (m + n)) ℝ) =
        (Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ) *
          Matrix.diagonal (signed_singular_value_profile Y) *
          ((Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ)ᵀ) := by
  first
  | exact _root_.dilation_fan_equality_implies_common_ordered_diagonalization
  | exact _root_.dilation_fan_equality_implies_common_ordered_diagonalization (X := X) (Y := Y) (hEq := hEq)
  | solve | apply _root_.dilation_fan_equality_implies_common_ordered_diagonalization <;> assumption

#print axioms recovered_75

lemma recovered_76
    (X Y : Matrix (Fin m) (Fin n) ℝ) :
    dotProduct
        (symmetric_eigenvalue_function (symmetric_dilation_symmetricMatrix X))
        (symmetric_eigenvalue_function (symmetric_dilation_symmetricMatrix Y)) =
      2 * dotProduct (singular_value_function X) (singular_value_function Y) := by
  first
  | exact _root_.dotProduct_symmetric_eigenvalue_function_symmetric_dilation
  | exact _root_.dotProduct_symmetric_eigenvalue_function_symmetric_dilation (X := X) (Y := Y)
  | solve | apply _root_.dotProduct_symmetric_eigenvalue_function_symmetric_dilation <;> assumption

#print axioms recovered_76

lemma recovered_77
    (X Y : Matrix (Fin m) (Fin n) ℝ)
    (Q : Matrix.orthogonalGroup (Fin (m + n)) ℝ)
    (hQX :
      (symmetric_dilation X : Matrix (Fin (m + n)) (Fin (m + n)) ℝ) =
        (Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ) *
          Matrix.diagonal (signed_singular_value_profile X) *
          ((Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ)ᵀ))
    (hQY :
      (symmetric_dilation Y : Matrix (Fin (m + n)) (Fin (m + n)) ℝ) =
        (Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ) *
          Matrix.diagonal (signed_singular_value_profile Y) *
          ((Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ)ᵀ)) :
    symmetric_dilation X * symmetric_dilation Y =
      symmetric_dilation Y * symmetric_dilation X := by
  first
  | exact _root_.common_ordered_dilation_diagonalization_commute
  | exact _root_.common_ordered_dilation_diagonalization_commute (X := X) (Y := Y) (Q := Q) (hQX := hQX) (hQY := hQY)
  | solve | apply _root_.common_ordered_dilation_diagonalization_commute <;> assumption

#print axioms recovered_77

lemma recovered_78
    (X Y : Matrix (Fin m) (Fin n) ℝ)
    (hcomm :
      symmetric_dilation X * symmetric_dilation Y =
        symmetric_dilation Y * symmetric_dilation X) :
    (Xᵀ * Y).IsSymm ∧ (X * Yᵀ).IsSymm := by
  first
  | exact _root_.symmetric_dilation_commute_implies_cross_gram_isSymm
  | exact _root_.symmetric_dilation_commute_implies_cross_gram_isSymm (X := X) (Y := Y) (hcomm := hcomm)
  | solve | apply _root_.symmetric_dilation_commute_implies_cross_gram_isSymm <;> assumption

#print axioms recovered_78

lemma recovered_79
    (X : Matrix (Fin m) (Fin n) ℝ) (u : Fin m → ℝ) (v : Fin n → ℝ) :
    block_symmetric_dilation X *ᵥ Sum.elim u v =
      Sum.elim (X.mulVec v) (Xᵀ.mulVec u) := by
  first
  | exact _root_.block_symmetric_dilation_mulVec_split
  | exact _root_.block_symmetric_dilation_mulVec_split (X := X) (u := u) (v := v)
  | solve | apply _root_.block_symmetric_dilation_mulVec_split <;> assumption

#print axioms recovered_79

lemma recovered_80
    (X Y : Matrix (Fin m) (Fin n) ℝ)
    (Q : Matrix.orthogonalGroup (Fin (m + n)) ℝ)
    (hQX :
      (symmetric_dilation X : Matrix (Fin (m + n)) (Fin (m + n)) ℝ) =
        (Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ) *
          Matrix.diagonal (signed_singular_value_profile X) *
          ((Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ)ᵀ))
    (hQY :
      (symmetric_dilation Y : Matrix (Fin (m + n)) (Fin (m + n)) ℝ) =
        (Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ) *
          Matrix.diagonal (signed_singular_value_profile Y) *
          ((Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ)ᵀ))
    (i : Fin (min m n)) :
    let j : Fin (m + n) := ⟨i.1, by
      omega⟩
    let q : Fin (m + n) → ℝ := (Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ).col j
    let u : Fin m → ℝ := fun r ↦ q (finSumFinEquiv (Sum.inl r))
    let v : Fin n → ℝ := fun c ↦ q (finSumFinEquiv (Sum.inr c))
    X.mulVec v = singular_value_function X i • u ∧
      Xᵀ.mulVec u = singular_value_function X i • v ∧
      Y.mulVec v = singular_value_function Y i • u ∧
      Yᵀ.mulVec u = singular_value_function Y i • v := by
  first
  | exact _root_.head_dilation_column_common_singular_vector_equations
  | exact _root_.head_dilation_column_common_singular_vector_equations (X := X) (Y := Y) (Q := Q) (hQX := hQX) (hQY := hQY) (i := i)
  | solve | apply _root_.head_dilation_column_common_singular_vector_equations <;> assumption

#print axioms recovered_80

lemma recovered_81
    (X Y : Matrix (Fin m) (Fin n) ℝ)
    (Q : Matrix.orthogonalGroup (Fin (m + n)) ℝ)
    (hQX :
      (symmetric_dilation X : Matrix (Fin (m + n)) (Fin (m + n)) ℝ) =
        (Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ) *
          Matrix.diagonal (signed_singular_value_profile X) *
          ((Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ)ᵀ))
    (hQY :
      (symmetric_dilation Y : Matrix (Fin (m + n)) (Fin (m + n)) ℝ) =
        (Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ) *
          Matrix.diagonal (signed_singular_value_profile Y) *
          ((Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ)ᵀ))
    (i : Fin (min m n)) :
    let j : Fin (m + n) := ⟨i.1, by
      omega⟩
    let q : Fin (m + n) → ℝ := (Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ).col j
    let u : Fin m → ℝ := fun r ↦ q (finSumFinEquiv (Sum.inl r))
    let v : Fin n → ℝ := fun c ↦ q (finSumFinEquiv (Sum.inr c))
    block_symmetric_dilation X *ᵥ Sum.elim u (-v) =
        -singular_value_function X i • Sum.elim u (-v) ∧
      block_symmetric_dilation Y *ᵥ Sum.elim u (-v) =
        -singular_value_function Y i • Sum.elim u (-v) := by
  first
  | exact _root_.head_dilation_column_block_sign_companion_equations
  | exact _root_.head_dilation_column_block_sign_companion_equations (X := X) (Y := Y) (Q := Q) (hQX := hQX) (hQY := hQY) (i := i)
  | solve | apply _root_.head_dilation_column_block_sign_companion_equations <;> assumption

#print axioms recovered_81

lemma recovered_82 {k : ℕ}
    (Q : Matrix.orthogonalGroup (Fin k) ℝ) (i j : Fin k) :
    dotProduct ((Q : Matrix (Fin k) (Fin k) ℝ).col i) ((Q : Matrix (Fin k) (Fin k) ℝ).col j) =
      if i = j then 1 else 0 := by
  first
  | exact _root_.orthogonalGroup_col_dotProduct_eq_ite
  | exact _root_.orthogonalGroup_col_dotProduct_eq_ite (k := k) (Q := Q) (i := i) (j := j)
  | solve | apply _root_.orthogonalGroup_col_dotProduct_eq_ite <;> assumption

#print axioms recovered_82

lemma recovered_83
    (X Y : Matrix (Fin m) (Fin n) ℝ)
    (Q : Matrix.orthogonalGroup (Fin (m + n)) ℝ)
    (hQX :
      (symmetric_dilation X : Matrix (Fin (m + n)) (Fin (m + n)) ℝ) =
        (Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ) *
          Matrix.diagonal (signed_singular_value_profile X) *
          ((Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ)ᵀ))
    (hQY :
      (symmetric_dilation Y : Matrix (Fin (m + n)) (Fin (m + n)) ℝ) =
        (Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ) *
          Matrix.diagonal (signed_singular_value_profile Y) *
          ((Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ)ᵀ))
    (i : Fin (min m n)) :
    let j : Fin (m + n) := ⟨i.1, by
      omega⟩
    let q : Fin (m + n) → ℝ := (Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ).col j
    let u : Fin m → ℝ := fun r ↦ q (finSumFinEquiv (Sum.inl r))
    let v : Fin n → ℝ := fun c ↦ q (finSumFinEquiv (Sum.inr c))
    block_symmetric_dilation X *ᵥ Sum.elim u v =
        singular_value_function X i • Sum.elim u v ∧
      block_symmetric_dilation Y *ᵥ Sum.elim u v =
        singular_value_function Y i • Sum.elim u v := by
  first
  | exact _root_.head_dilation_column_block_eigenvector_equations
  | exact _root_.head_dilation_column_block_eigenvector_equations (X := X) (Y := Y) (Q := Q) (hQX := hQX) (hQY := hQY) (i := i)
  | solve | apply _root_.head_dilation_column_block_eigenvector_equations <;> assumption

#print axioms recovered_83

lemma recovered_84
    (Q : Matrix.orthogonalGroup (Fin (m + n)) ℝ)
    (i j : Fin (min m n)) :
    let ji : Fin (m + n) := ⟨i.1, by
      omega⟩
    let jj : Fin (m + n) := ⟨j.1, by
      omega⟩
    let qi : Fin (m + n) → ℝ := (Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ).col ji
    let qj : Fin (m + n) → ℝ := (Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ).col jj
    let ui : Fin m → ℝ := fun r ↦ qi (finSumFinEquiv (Sum.inl r))
    let vi : Fin n → ℝ := fun c ↦ qi (finSumFinEquiv (Sum.inr c))
    let uj : Fin m → ℝ := fun r ↦ qj (finSumFinEquiv (Sum.inl r))
    let vj : Fin n → ℝ := fun c ↦ qj (finSumFinEquiv (Sum.inr c))
    dotProduct ui uj + dotProduct vi vj = if i = j then 1 else 0 := by
  first
  | exact _root_.head_dilation_column_block_dotProduct_add_eq_ite
  | exact _root_.head_dilation_column_block_dotProduct_add_eq_ite (Q := Q) (i := i) (j := j)
  | solve | apply _root_.head_dilation_column_block_dotProduct_add_eq_ite <;> assumption

#print axioms recovered_84

lemma recovered_85
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (hA : A.IsSymm)
    (x y : ι → ℝ) {a b : ℝ}
    (hx : A *ᵥ x = a • x) (hy : A *ᵥ y = b • y) (hab : a ≠ b) :
    dotProduct x y = 0 := by
  first
  | exact _root_.dotProduct_eq_zero_of_isSymm_mulVec_eq_smul_of_ne
  | exact _root_.dotProduct_eq_zero_of_isSymm_mulVec_eq_smul_of_ne (ι := ι) (A := A) (hA := hA) (x := x) (y := y) (a := a) (b := b) (hx := hx) (hy := hy) (hab := hab)
  | solve | apply _root_.dotProduct_eq_zero_of_isSymm_mulVec_eq_smul_of_ne <;> assumption

#print axioms recovered_85

lemma recovered_86
    (X Y : Matrix (Fin m) (Fin n) ℝ)
    (Q : Matrix.orthogonalGroup (Fin (m + n)) ℝ)
    (hQX :
      (symmetric_dilation X : Matrix (Fin (m + n)) (Fin (m + n)) ℝ) =
        (Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ) *
          Matrix.diagonal (signed_singular_value_profile X) *
          ((Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ)ᵀ))
    (hQY :
      (symmetric_dilation Y : Matrix (Fin (m + n)) (Fin (m + n)) ℝ) =
        (Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ) *
          Matrix.diagonal (signed_singular_value_profile Y) *
          ((Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ)ᵀ))
    (i j : Fin (min m n))
    (hi : singular_value_function X i ≠ 0 ∨ singular_value_function Y i ≠ 0)
    (hj : singular_value_function X j ≠ 0 ∨ singular_value_function Y j ≠ 0) :
    let ji : Fin (m + n) := ⟨i.1, by
      omega⟩
    let jj : Fin (m + n) := ⟨j.1, by
      omega⟩
    let qi : Fin (m + n) → ℝ := (Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ).col ji
    let qj : Fin (m + n) → ℝ := (Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ).col jj
    let ui : Fin m → ℝ := fun r ↦ qi (finSumFinEquiv (Sum.inl r))
    let vi : Fin n → ℝ := fun c ↦ qi (finSumFinEquiv (Sum.inr c))
    let uj : Fin m → ℝ := fun r ↦ qj (finSumFinEquiv (Sum.inl r))
    let vj : Fin n → ℝ := fun c ↦ qj (finSumFinEquiv (Sum.inr c))
    dotProduct ui uj - dotProduct vi vj = 0 := by
  first
  | exact _root_.active_head_dilation_column_block_dotProduct_sub_eq_zero
  | exact _root_.active_head_dilation_column_block_dotProduct_sub_eq_zero (X := X) (Y := Y) (Q := Q) (hQX := hQX) (hQY := hQY) (i := i) (j := j) (hi := hi) (hj := hj)
  | solve | apply _root_.active_head_dilation_column_block_dotProduct_sub_eq_zero <;> assumption

#print axioms recovered_86

lemma recovered_87
    (X Y : Matrix (Fin m) (Fin n) ℝ)
    (Q : Matrix.orthogonalGroup (Fin (m + n)) ℝ)
    (hQX :
      (symmetric_dilation X : Matrix (Fin (m + n)) (Fin (m + n)) ℝ) =
        (Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ) *
          Matrix.diagonal (signed_singular_value_profile X) *
          ((Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ)ᵀ))
    (hQY :
      (symmetric_dilation Y : Matrix (Fin (m + n)) (Fin (m + n)) ℝ) =
        (Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ) *
          Matrix.diagonal (signed_singular_value_profile Y) *
          ((Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ)ᵀ))
    (i j : Fin (min m n))
    (hi : singular_value_function X i ≠ 0 ∨ singular_value_function Y i ≠ 0)
    (hj : singular_value_function X j ≠ 0 ∨ singular_value_function Y j ≠ 0) :
    let ji : Fin (m + n) := ⟨i.1, by
      omega⟩
    let jj : Fin (m + n) := ⟨j.1, by
      omega⟩
    let qi : Fin (m + n) → ℝ := (Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ).col ji
    let qj : Fin (m + n) → ℝ := (Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ).col jj
    let ui : Fin m → ℝ := fun r ↦ qi (finSumFinEquiv (Sum.inl r))
    let vi : Fin n → ℝ := fun c ↦ qi (finSumFinEquiv (Sum.inr c))
    let uj : Fin m → ℝ := fun r ↦ qj (finSumFinEquiv (Sum.inl r))
    let vj : Fin n → ℝ := fun c ↦ qj (finSumFinEquiv (Sum.inr c))
    dotProduct ui uj = (if i = j then (1 : ℝ) / 2 else (0 : ℝ)) ∧
      dotProduct vi vj = (if i = j then (1 : ℝ) / 2 else (0 : ℝ)) := by
  first
  | exact _root_.active_head_dilation_column_block_dotProduct_eq_half_ite
  | exact _root_.active_head_dilation_column_block_dotProduct_eq_half_ite (X := X) (Y := Y) (Q := Q) (hQX := hQX) (hQY := hQY) (i := i) (j := j) (hi := hi) (hj := hj)
  | solve | apply _root_.active_head_dilation_column_block_dotProduct_eq_half_ite <;> assumption

#print axioms recovered_87

lemma recovered_88
    (X Y : Matrix (Fin m) (Fin n) ℝ)
    (Q : Matrix.orthogonalGroup (Fin (m + n)) ℝ)
    (hQX :
      (symmetric_dilation X : Matrix (Fin (m + n)) (Fin (m + n)) ℝ) =
        (Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ) *
          Matrix.diagonal (signed_singular_value_profile X) *
          ((Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ)ᵀ))
    (hQY :
      (symmetric_dilation Y : Matrix (Fin (m + n)) (Fin (m + n)) ℝ) =
        (Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ) *
          Matrix.diagonal (signed_singular_value_profile Y) *
          ((Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ)ᵀ))
    (i : Fin (min m n)) :
    let j : Fin (m + n) := ⟨i.1, by
      omega⟩
    let q : Fin (m + n) → ℝ := (Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ).col j
    let u : Fin m → ℝ := fun r ↦ q (finSumFinEquiv (Sum.inl r))
    let v : Fin n → ℝ := fun c ↦ q (finSumFinEquiv (Sum.inr c))
    Matrix.toEuclideanLin X (WithLp.toLp 2 v) =
        singular_value_function X i • WithLp.toLp 2 u ∧
      Matrix.toEuclideanLin Xᵀ (WithLp.toLp 2 u) =
        singular_value_function X i • WithLp.toLp 2 v ∧
      Matrix.toEuclideanLin Y (WithLp.toLp 2 v) =
        singular_value_function Y i • WithLp.toLp 2 u ∧
      Matrix.toEuclideanLin Yᵀ (WithLp.toLp 2 u) =
        singular_value_function Y i • WithLp.toLp 2 v := by
  first
  | exact _root_.head_dilation_column_common_singular_vector_equations_euclidean
  | exact _root_.head_dilation_column_common_singular_vector_equations_euclidean (X := X) (Y := Y) (Q := Q) (hQX := hQX) (hQY := hQY) (i := i)
  | solve | apply _root_.head_dilation_column_common_singular_vector_equations_euclidean <;> assumption

#print axioms recovered_88

lemma recovered_89
    (X : Matrix (Fin m) (Fin n) ℝ)
    (b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) :
    (∑ j, ‖Matrix.toEuclideanLin X (b j)‖ ^ (2 : ℕ)) =
      Matrix.trace (Xᵀ * X) := by
  first
  | exact _root_.sum_sq_norm_toEuclideanLin_on_orthonormalBasis_eq_trace_transpose_mul
  | exact _root_.sum_sq_norm_toEuclideanLin_on_orthonormalBasis_eq_trace_transpose_mul (X := X) (b := b)
  | solve | apply _root_.sum_sq_norm_toEuclideanLin_on_orthonormalBasis_eq_trace_transpose_mul <;> assumption

#print axioms recovered_89

lemma recovered_90 {k : ℕ} (u v : Fin k → ℝ) :
    inner ℝ ((Real.sqrt 2 : ℝ) • WithLp.toLp 2 u) ((Real.sqrt 2 : ℝ) • WithLp.toLp 2 v) =
      2 * dotProduct u v := by
  first
  | exact _root_.scaled_toLp_inner_eq_two_dotProduct
  | exact _root_.scaled_toLp_inner_eq_two_dotProduct (k := k) (u := u) (v := v)
  | solve | apply _root_.scaled_toLp_inner_eq_two_dotProduct <;> assumption

#print axioms recovered_90

lemma recovered_91
    (X Y : Matrix (Fin m) (Fin n) ℝ)
    (Q : Matrix.orthogonalGroup (Fin (m + n)) ℝ)
    (hQX :
      (symmetric_dilation X : Matrix (Fin (m + n)) (Fin (m + n)) ℝ) =
        (Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ) *
          Matrix.diagonal (signed_singular_value_profile X) *
          ((Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ)ᵀ))
    (hQY :
      (symmetric_dilation Y : Matrix (Fin (m + n)) (Fin (m + n)) ℝ) =
        (Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ) *
          Matrix.diagonal (signed_singular_value_profile Y) *
          ((Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ)ᵀ))
    (i j : Fin (min m n))
    (hi : singular_value_function X i ≠ 0 ∨ singular_value_function Y i ≠ 0)
    (hj : singular_value_function X j ≠ 0 ∨ singular_value_function Y j ≠ 0) :
    let ji : Fin (m + n) := ⟨i.1, by
      omega⟩
    let jj : Fin (m + n) := ⟨j.1, by
      omega⟩
    let qi : Fin (m + n) → ℝ := (Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ).col ji
    let qj : Fin (m + n) → ℝ := (Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ).col jj
    let ui : Fin m → ℝ := fun r ↦ qi (finSumFinEquiv (Sum.inl r))
    let vi : Fin n → ℝ := fun c ↦ qi (finSumFinEquiv (Sum.inr c))
    let uj : Fin m → ℝ := fun r ↦ qj (finSumFinEquiv (Sum.inl r))
    let vj : Fin n → ℝ := fun c ↦ qj (finSumFinEquiv (Sum.inr c))
    inner ℝ ((Real.sqrt 2 : ℝ) • WithLp.toLp 2 ui)
        ((Real.sqrt 2 : ℝ) • WithLp.toLp 2 uj) = (if i = j then 1 else 0) ∧
      inner ℝ ((Real.sqrt 2 : ℝ) • WithLp.toLp 2 vi)
        ((Real.sqrt 2 : ℝ) • WithLp.toLp 2 vj) = (if i = j then 1 else 0) := by
  first
  | exact _root_.scaled_active_head_block_inner_eq_ite
  | exact _root_.scaled_active_head_block_inner_eq_ite (X := X) (Y := Y) (Q := Q) (hQX := hQX) (hQY := hQY) (i := i) (j := j) (hi := hi) (hj := hj)
  | solve | apply _root_.scaled_active_head_block_inner_eq_ite <;> assumption

#print axioms recovered_91

def recovered_92
    (X Y : Matrix (Fin m) (Fin n) ℝ) : Set (Fin (min m n)) :=
  {i | singular_value_function X i ≠ 0 ∨ singular_value_function Y i ≠ 0}

/-  Helper for Theorem 7.4: after scaling by `√2`, the active left singular directions extracted
from the common dilation basis form an orthonormal family. -/

example : @recovered_92 = @_root_.common_active_singular_index_set := rfl
#print axioms recovered_92

lemma recovered_93
    (X Y : Matrix (Fin m) (Fin n) ℝ)
    (Q : Matrix.orthogonalGroup (Fin (m + n)) ℝ)
    (hQX :
      (symmetric_dilation X : Matrix (Fin (m + n)) (Fin (m + n)) ℝ) =
        (Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ) *
          Matrix.diagonal (signed_singular_value_profile X) *
          ((Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ)ᵀ))
    (hQY :
      (symmetric_dilation Y : Matrix (Fin (m + n)) (Fin (m + n)) ℝ) =
        (Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ) *
          Matrix.diagonal (signed_singular_value_profile Y) *
          ((Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ)ᵀ)) :
    Orthonormal ℝ
      (fun i : common_active_singular_index_set X Y ↦
        (Real.sqrt 2 : ℝ) •
          WithLp.toLp 2
            (fun r ↦
              ((Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ).col
                ⟨i.1.1, by
                  omega⟩) (finSumFinEquiv (Sum.inl r)))) := by
  first
  | exact _root_.scaled_active_left_family_orthonormal
  | exact _root_.scaled_active_left_family_orthonormal (X := X) (Y := Y) (Q := Q) (hQX := hQX) (hQY := hQY)
  | solve | apply _root_.scaled_active_left_family_orthonormal <;> assumption

#print axioms recovered_93

lemma recovered_94
    (X Y : Matrix (Fin m) (Fin n) ℝ)
    (Q : Matrix.orthogonalGroup (Fin (m + n)) ℝ)
    (hQX :
      (symmetric_dilation X : Matrix (Fin (m + n)) (Fin (m + n)) ℝ) =
        (Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ) *
          Matrix.diagonal (signed_singular_value_profile X) *
          ((Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ)ᵀ))
    (hQY :
      (symmetric_dilation Y : Matrix (Fin (m + n)) (Fin (m + n)) ℝ) =
        (Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ) *
          Matrix.diagonal (signed_singular_value_profile Y) *
          ((Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ)ᵀ)) :
    Orthonormal ℝ
      (fun i : common_active_singular_index_set X Y ↦
        (Real.sqrt 2 : ℝ) •
          WithLp.toLp 2
            (fun c ↦
              ((Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ).col
                ⟨i.1.1, by
                  omega⟩) (finSumFinEquiv (Sum.inr c)))) := by
  first
  | exact _root_.scaled_active_right_family_orthonormal
  | exact _root_.scaled_active_right_family_orthonormal (X := X) (Y := Y) (Q := Q) (hQX := hQX) (hQY := hQY)
  | solve | apply _root_.scaled_active_right_family_orthonormal <;> assumption

#print axioms recovered_94

lemma recovered_95
    (X Y : Matrix (Fin m) (Fin n) ℝ)
    (Q : Matrix.orthogonalGroup (Fin (m + n)) ℝ)
    (hQX :
      (symmetric_dilation X : Matrix (Fin (m + n)) (Fin (m + n)) ℝ) =
        (Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ) *
          Matrix.diagonal (signed_singular_value_profile X) *
          ((Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ)ᵀ))
    (hQY :
      (symmetric_dilation Y : Matrix (Fin (m + n)) (Fin (m + n)) ℝ) =
        (Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ) *
          Matrix.diagonal (signed_singular_value_profile Y) *
          ((Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ)ᵀ))
    (i : Fin (min m n))
    (hXi : singular_value_function X i = 0)
    (hYi : singular_value_function Y i = 0) :
    let j : Fin (m + n) := ⟨i.1, by
      omega⟩
    let q : Fin (m + n) → ℝ := (Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ).col j
    let u : Fin m → ℝ := fun r ↦ q (finSumFinEquiv (Sum.inl r))
    let v : Fin n → ℝ := fun c ↦ q (finSumFinEquiv (Sum.inr c))
    block_symmetric_dilation X *ᵥ Sum.elim u v = 0 ∧
      block_symmetric_dilation Y *ᵥ Sum.elim u v = 0 ∧
      block_symmetric_dilation X *ᵥ Sum.elim u (-v) = 0 ∧
      block_symmetric_dilation Y *ᵥ Sum.elim u (-v) = 0 := by
  first
  | exact _root_.inactive_head_columns_are_joint_zero_eigenvectors
  | exact _root_.inactive_head_columns_are_joint_zero_eigenvectors (X := X) (Y := Y) (Q := Q) (hQX := hQX) (hQY := hQY) (i := i) (hXi := hXi) (hYi := hYi)
  | solve | apply _root_.inactive_head_columns_are_joint_zero_eigenvectors <;> assumption

#print axioms recovered_95

lemma recovered_96
    (X Y : Matrix (Fin m) (Fin n) ℝ)
    (Q : Matrix.orthogonalGroup (Fin (m + n)) ℝ)
    (hQX :
      (symmetric_dilation X : Matrix (Fin (m + n)) (Fin (m + n)) ℝ) =
        (Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ) *
          Matrix.diagonal (signed_singular_value_profile X) *
          ((Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ)ᵀ))
    (hQY :
      (symmetric_dilation Y : Matrix (Fin (m + n)) (Fin (m + n)) ℝ) =
        (Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ) *
          Matrix.diagonal (signed_singular_value_profile Y) *
          ((Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ)ᵀ)) :
    ∃ bU : OrthonormalBasis (Fin m) ℝ (EuclideanSpace ℝ (Fin m)),
      ∃ bV : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)),
        (∀ i : common_active_singular_index_set X Y,
          bU ⟨i.1.1, Nat.lt_of_lt_of_le i.1.2 (Nat.min_le_left m n)⟩ =
            (Real.sqrt 2 : ℝ) •
              WithLp.toLp 2
                (fun r ↦
                  ((Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ).col
                    ⟨i.1.1, by
                      omega⟩) (finSumFinEquiv (Sum.inl r)))) ∧
        (∀ i : common_active_singular_index_set X Y,
          bV ⟨i.1.1, Nat.lt_of_lt_of_le i.1.2 (Nat.min_le_right m n)⟩ =
            (Real.sqrt 2 : ℝ) •
              WithLp.toLp 2
                (fun c ↦
                  ((Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ).col
                    ⟨i.1.1, by
                      omega⟩) (finSumFinEquiv (Sum.inr c)))) := by
  first
  | exact _root_.active_head_coordinate_basis_extensions
  | exact _root_.active_head_coordinate_basis_extensions (X := X) (Y := Y) (Q := Q) (hQX := hQX) (hQY := hQY)
  | solve | apply _root_.active_head_coordinate_basis_extensions <;> assumption

#print axioms recovered_96

lemma recovered_97
    (X Y : Matrix (Fin m) (Fin n) ℝ)
    (Q : Matrix.orthogonalGroup (Fin (m + n)) ℝ)
    (hQX :
      (symmetric_dilation X : Matrix (Fin (m + n)) (Fin (m + n)) ℝ) =
        (Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ) *
          Matrix.diagonal (signed_singular_value_profile X) *
          ((Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ)ᵀ))
    (hQY :
      (symmetric_dilation Y : Matrix (Fin (m + n)) (Fin (m + n)) ℝ) =
        (Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ) *
          Matrix.diagonal (signed_singular_value_profile Y) *
          ((Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ)ᵀ))
    (bU : OrthonormalBasis (Fin m) ℝ (EuclideanSpace ℝ (Fin m)))
    (bV : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)))
    (hbU :
      ∀ i : common_active_singular_index_set X Y,
        bU ⟨i.1.1, Nat.lt_of_lt_of_le i.1.2 (Nat.min_le_left m n)⟩ =
          (Real.sqrt 2 : ℝ) •
            WithLp.toLp 2
              (fun r ↦
                ((Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ).col
                  ⟨i.1.1, by
                    omega⟩) (finSumFinEquiv (Sum.inl r))))
    (hbV :
      ∀ i : common_active_singular_index_set X Y,
        bV ⟨i.1.1, Nat.lt_of_lt_of_le i.1.2 (Nat.min_le_right m n)⟩ =
          (Real.sqrt 2 : ℝ) •
            WithLp.toLp 2
              (fun c ↦
                ((Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ).col
                  ⟨i.1.1, by
                    omega⟩) (finSumFinEquiv (Sum.inr c)))) :
    ∀ i : common_active_singular_index_set X Y,
      Matrix.toEuclideanLin X
          (bV ⟨i.1.1, Nat.lt_of_lt_of_le i.1.2 (Nat.min_le_right m n)⟩) =
        singular_value_function X i.1 •
          bU ⟨i.1.1, Nat.lt_of_lt_of_le i.1.2 (Nat.min_le_left m n)⟩ ∧
      Matrix.toEuclideanLin Xᵀ
          (bU ⟨i.1.1, Nat.lt_of_lt_of_le i.1.2 (Nat.min_le_left m n)⟩) =
        singular_value_function X i.1 •
          bV ⟨i.1.1, Nat.lt_of_lt_of_le i.1.2 (Nat.min_le_right m n)⟩ ∧
      Matrix.toEuclideanLin Y
          (bV ⟨i.1.1, Nat.lt_of_lt_of_le i.1.2 (Nat.min_le_right m n)⟩) =
        singular_value_function Y i.1 •
          bU ⟨i.1.1, Nat.lt_of_lt_of_le i.1.2 (Nat.min_le_left m n)⟩ ∧
      Matrix.toEuclideanLin Yᵀ
          (bU ⟨i.1.1, Nat.lt_of_lt_of_le i.1.2 (Nat.min_le_left m n)⟩) =
        singular_value_function Y i.1 •
          bV ⟨i.1.1, Nat.lt_of_lt_of_le i.1.2 (Nat.min_le_right m n)⟩ := by
  first
  | exact _root_.active_basis_extension_column_equations
  | exact _root_.active_basis_extension_column_equations (X := X) (Y := Y) (Q := Q) (hQX := hQX) (hQY := hQY) (bU := bU) (bV := bV) (hbU := hbU) (hbV := hbV)
  | solve | apply _root_.active_basis_extension_column_equations <;> assumption

#print axioms recovered_97

lemma recovered_98
    (X Y : Matrix (Fin m) (Fin n) ℝ)
    (bU : OrthonormalBasis (Fin m) ℝ (EuclideanSpace ℝ (Fin m)))
    (bV : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)))
    (eU : common_active_singular_index_set X Y ↪ Fin m)
    (eV : common_active_singular_index_set X Y ↪ Fin n)
    (hactive_columns :
      ∀ i : common_active_singular_index_set X Y,
        Matrix.toEuclideanLin X (bV (eV i)) =
          singular_value_function X i.1 • bU (eU i) ∧
        Matrix.toEuclideanLin Xᵀ (bU (eU i)) =
          singular_value_function X i.1 • bV (eV i) ∧
        Matrix.toEuclideanLin Y (bV (eV i)) =
          singular_value_function Y i.1 • bU (eU i) ∧
        Matrix.toEuclideanLin Yᵀ (bU (eU i)) =
          singular_value_function Y i.1 • bV (eV i)) :
    ∀ i : common_active_singular_index_set X Y,
      ‖Matrix.toEuclideanLin X (bV (eV i))‖ ^ (2 : ℕ) =
          singular_value_function X i.1 ^ (2 : ℕ) ∧
        ‖Matrix.toEuclideanLin Y (bV (eV i))‖ ^ (2 : ℕ) =
          singular_value_function Y i.1 ^ (2 : ℕ) := by
  first
  | exact _root_.active_basis_extension_sq_norms
  | exact _root_.active_basis_extension_sq_norms (X := X) (Y := Y) (bU := bU) (bV := bV) (eU := eU) (eV := eV) (hactive_columns := hactive_columns)
  | solve | apply _root_.active_basis_extension_sq_norms <;> assumption

#print axioms recovered_98

lemma recovered_99
    (X Y : Matrix (Fin m) (Fin n) ℝ)
    (bV : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)))
    (eV : common_active_singular_index_set X Y ↪ Fin n)
    (hactive_sq_norms :
      ∀ i : common_active_singular_index_set X Y,
        ‖Matrix.toEuclideanLin X (bV (eV i))‖ ^ (2 : ℕ) =
            singular_value_function X i.1 ^ (2 : ℕ) ∧
          ‖Matrix.toEuclideanLin Y (bV (eV i))‖ ^ (2 : ℕ) =
            singular_value_function Y i.1 ^ (2 : ℕ))
    (hinactive_eq_zero :
      ∀ i : Fin (min m n), i ∉ common_active_singular_index_set X Y →
        singular_value_function X i = 0 ∧ singular_value_function Y i = 0) :
    ∀ j : Fin n, j ∉ Set.range eV →
      Matrix.toEuclideanLin X (bV j) = 0 ∧ Matrix.toEuclideanLin Y (bV j) = 0 := by
  first
  | exact _root_.basis_extension_right_complement_common_kernel_from_trace_exhaustion
  | exact _root_.basis_extension_right_complement_common_kernel_from_trace_exhaustion (X := X) (Y := Y) (bV := bV) (eV := eV) (hactive_sq_norms := hactive_sq_norms) (hinactive_eq_zero := hinactive_eq_zero)
  | solve | apply _root_.basis_extension_right_complement_common_kernel_from_trace_exhaustion <;> assumption

#print axioms recovered_99

lemma recovered_100
    (X Y : Matrix (Fin m) (Fin n) ℝ)
    (eV : common_active_singular_index_set X Y ↪ Fin n)
    (heV : ∀ i : common_active_singular_index_set X Y, (eV i).1 = i.1.1) :
    ∀ {j : Fin n}, j ∉ Set.range eV →
      ∀ i : Fin m,
        singular_value_diagonal_matrix X i j = 0 ∧
          singular_value_diagonal_matrix Y i j = 0 := by
  first
  | exact _root_.singular_value_diagonal_entry_eq_zero_of_not_mem_active_range
  | exact _root_.singular_value_diagonal_entry_eq_zero_of_not_mem_active_range (X := X) (Y := Y) (eV := eV) (heV := heV)
  | solve | apply _root_.singular_value_diagonal_entry_eq_zero_of_not_mem_active_range <;> assumption

#print axioms recovered_100

lemma recovered_101
    (X Y : Matrix (Fin m) (Fin n) ℝ)
    (bU : OrthonormalBasis (Fin m) ℝ (EuclideanSpace ℝ (Fin m)))
    (bV : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)))
    (eU : common_active_singular_index_set X Y ↪ Fin m)
    (eV : common_active_singular_index_set X Y ↪ Fin n)
    (heU : ∀ i : common_active_singular_index_set X Y, (eU i).1 = i.1.1)
    (heV : ∀ i : common_active_singular_index_set X Y, (eV i).1 = i.1.1)
    (hactive_columns :
      ∀ i : common_active_singular_index_set X Y,
        Matrix.toEuclideanLin X (bV (eV i)) =
          singular_value_function X i.1 • bU (eU i) ∧
        Matrix.toEuclideanLin Xᵀ (bU (eU i)) =
          singular_value_function X i.1 • bV (eV i) ∧
        Matrix.toEuclideanLin Y (bV (eV i)) =
          singular_value_function Y i.1 • bU (eU i) ∧
        Matrix.toEuclideanLin Yᵀ (bU (eU i)) =
          singular_value_function Y i.1 • bV (eV i))
    (hkernel :
      ∀ j : Fin n, j ∉ Set.range eV →
        Matrix.toEuclideanLin X (bV j) = 0 ∧ Matrix.toEuclideanLin Y (bV j) = 0)
    (hzero_diagonal :
      ∀ {j : Fin n}, j ∉ Set.range eV →
        ∀ i : Fin m,
          singular_value_diagonal_matrix X i j = 0 ∧
            singular_value_diagonal_matrix Y i j = 0) :
    ∃ U : Matrix.orthogonalGroup (Fin m) ℝ,
      ∃ V : Matrix.orthogonalGroup (Fin n) ℝ,
        X * (V : Matrix (Fin n) (Fin n) ℝ) =
            (U : Matrix (Fin m) (Fin m) ℝ) * singular_value_diagonal_matrix X ∧
          Y * (V : Matrix (Fin n) (Fin n) ℝ) =
            (U : Matrix (Fin m) (Fin m) ℝ) * singular_value_diagonal_matrix Y := by
  first
  | exact _root_.paired_column_basis_extension_columnwise_diagonalization
  | exact _root_.paired_column_basis_extension_columnwise_diagonalization (X := X) (Y := Y) (bU := bU) (bV := bV) (eU := eU) (eV := eV) (heU := heU) (heV := heV) (hactive_columns := hactive_columns) (hkernel := hkernel) (hzero_diagonal := hzero_diagonal)
  | solve | apply _root_.paired_column_basis_extension_columnwise_diagonalization <;> assumption

#print axioms recovered_101

lemma recovered_102
    (X Y : Matrix (Fin m) (Fin n) ℝ)
    (Q : Matrix.orthogonalGroup (Fin (m + n)) ℝ)
    (hQX :
      (symmetric_dilation X : Matrix (Fin (m + n)) (Fin (m + n)) ℝ) =
        (Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ) *
          Matrix.diagonal (signed_singular_value_profile X) *
          ((Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ)ᵀ))
    (hQY :
      (symmetric_dilation Y : Matrix (Fin (m + n)) (Fin (m + n)) ℝ) =
        (Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ) *
          Matrix.diagonal (signed_singular_value_profile Y) *
          ((Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ)ᵀ)) :
    has_simultaneous_nonincreasing_singular_value_decomposition X Y := by
  first
  | exact _root_.paired_column_extraction_from_common_ordered_dilation_basis
  | exact _root_.paired_column_extraction_from_common_ordered_dilation_basis (X := X) (Y := Y) (Q := Q) (hQX := hQX) (hQY := hQY)
  | solve | apply _root_.paired_column_extraction_from_common_ordered_dilation_basis <;> assumption

#print axioms recovered_102

lemma recovered_103
    (X Y : Matrix (Fin m) (Fin n) ℝ)
    (Q : Matrix.orthogonalGroup (Fin (m + n)) ℝ)
    (hQX :
      (symmetric_dilation X : Matrix (Fin (m + n)) (Fin (m + n)) ℝ) =
        (Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ) *
          Matrix.diagonal (signed_singular_value_profile X) *
          ((Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ)ᵀ))
    (hQY :
      (symmetric_dilation Y : Matrix (Fin (m + n)) (Fin (m + n)) ℝ) =
        (Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ) *
          Matrix.diagonal (signed_singular_value_profile Y) *
          ((Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ)ᵀ)) :
    has_simultaneous_nonincreasing_singular_value_decomposition X Y := by
  first
  | exact _root_.common_ordered_dilation_diagonalization_implies_simultaneous_svd
  | exact _root_.common_ordered_dilation_diagonalization_implies_simultaneous_svd (X := X) (Y := Y) (Q := Q) (hQX := hQX) (hQY := hQY)
  | solve | apply _root_.common_ordered_dilation_diagonalization_implies_simultaneous_svd <;> assumption

#print axioms recovered_103

lemma recovered_104
    (X Y : Matrix (Fin m) (Fin n) ℝ)
    (hEq :
      Matrix.trace
          (((symmetric_dilation_symmetricMatrix X : symmetricMatrices (m + n)) :
              Matrix (Fin (m + n)) (Fin (m + n)) ℝ) *
            ((symmetric_dilation_symmetricMatrix Y : symmetricMatrices (m + n)) :
              Matrix (Fin (m + n)) (Fin (m + n)) ℝ)) =
        dotProduct
          (symmetric_eigenvalue_function (symmetric_dilation_symmetricMatrix X))
          (symmetric_eigenvalue_function (symmetric_dilation_symmetricMatrix Y))) :
    has_simultaneous_nonincreasing_singular_value_decomposition X Y := by
  first
  | exact _root_.simultaneous_svd_of_dilation_fan_equality
  | exact _root_.simultaneous_svd_of_dilation_fan_equality (X := X) (Y := Y) (hEq := hEq)
  | solve | apply _root_.simultaneous_svd_of_dilation_fan_equality <;> assumption

#print axioms recovered_104

theorem recovered_105 (X Y : Matrix (Fin m) (Fin n) ℝ) :
    Matrix.trace (Xᵀ * Y) ≤
      dotProduct (singular_value_function X) (singular_value_function Y) := by
  first
  | exact _root_.von_neumann_trace_inequality
  | exact _root_.von_neumann_trace_inequality (X := X) (Y := Y)
  | solve | apply _root_.von_neumann_trace_inequality <;> assumption

#print axioms recovered_105

theorem recovered_106
    (X Y : Matrix (Fin m) (Fin n) ℝ) :
    Matrix.trace (Xᵀ * Y) =
        dotProduct (singular_value_function X) (singular_value_function Y) ↔
      has_simultaneous_nonincreasing_singular_value_decomposition X Y := by
  first
  | exact _root_.von_neumann_trace_inequality_eq_iff
  | exact _root_.von_neumann_trace_inequality_eq_iff (X := X) (Y := Y)
  | solve | apply _root_.von_neumann_trace_inequality_eq_iff <;> assumption

#print axioms recovered_106
end


end


end Recovery_F_c2c8f13716c2782e4e7b4be6
