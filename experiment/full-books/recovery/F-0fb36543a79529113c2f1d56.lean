import Lean
import Mathlib
import Analysis2_Tao_2022.Chap06.section01
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_0fb36543a79529113c2f1d56



section Chap06
section Section01

/-  Definition 6.1 (Row vectors): for a natural number `n`, an `n`-dimensional row
vector over `ℝ` is represented as a `1 × n` matrix; vector addition,
scalar multiplication, the zero vector, and additive inverses are the inherited
pointwise operations. -/

abbrev recovered_0 (n : ℕ) : Type := Matrix (Fin 1) (Fin n) ℝ

/-  Helper for Lemma 6.1: additive-group identities for vectors `Fin n → ℝ`. -/

example : @recovered_0 = @_root_.RowVector := rfl
#print axioms recovered_0

lemma recovered_1 (n : ℕ) :
    ∀ x y z : Fin n → ℝ,
      x + y = y + x ∧
        (x + y) + z = x + (y + z) ∧
          x + 0 = x ∧
            0 + x = x ∧
              x + (-x) = 0 ∧
                (-x) + x = 0 := by
  first
  | exact _root_.helperForLemma_6_1_additiveGroupIdentities
  | solve | apply _root_.helperForLemma_6_1_additiveGroupIdentities <;> assumption

#print axioms recovered_1

lemma recovered_2 (n : ℕ) :
    ∀ x : Fin n → ℝ, ∀ c d : ℝ,
      (c * d) • x = c • (d • x) ∧
        (1 : ℝ) • x = x := by
  first
  | exact _root_.helperForLemma_6_1_scalarAssociativityUnit
  | solve | apply _root_.helperForLemma_6_1_scalarAssociativityUnit <;> assumption

#print axioms recovered_2

lemma recovered_3 (n : ℕ) :
    ∀ x y : Fin n → ℝ, ∀ c d : ℝ,
      c • (x + y) = c • x + c • y ∧
        (c + d) • x = c • x + d • x := by
  first
  | exact _root_.helperForLemma_6_1_scalarDistributivity
  | solve | apply _root_.helperForLemma_6_1_scalarDistributivity <;> assumption

#print axioms recovered_3

lemma recovered_4 (n : ℕ) :
    ∀ x y z : Fin n → ℝ, ∀ c d : ℝ,
      x + y = y + x ∧
        (x + y) + z = x + (y + z) ∧
          x + 0 = x ∧
            0 + x = x ∧
              x + (-x) = 0 ∧
                (-x) + x = 0 ∧
                  (c * d) • x = c • (d • x) ∧
                    c • (x + y) = c • x + c • y ∧
                      (c + d) • x = c • x + d • x ∧
                        (1 : ℝ) • x = x := by
  first
  | exact _root_.rowVector_real_vector_space_identities
  | solve | apply _root_.rowVector_real_vector_space_identities <;> assumption

#print axioms recovered_4

abbrev recovered_5 (n : ℕ) : Type := Matrix (Fin n) (Fin 1) ℝ

/-  Definition 6.2 (Transpose): for `n : ℕ` and a row vector
`x = (x₁, …, xₙ) : RowVector n`, its transpose `xᵀ` is the `n × 1` column vector
with the same coordinates. Equivalently, an `n`-dimensional column vector is a
vector of the form `xᵀ` for some row vector `x`. -/

example : @recovered_5 = @_root_.ColumnVector := rfl
#print axioms recovered_5

def recovered_6 {n : ℕ} (x : RowVector n) : ColumnVector n := Matrix.transpose x

/-  Every `n`-dimensional column vector is the transpose of a row vector. -/

example : @recovered_6 = @_root_.rowVectorTranspose := rfl
#print axioms recovered_6

lemma recovered_7 (n : ℕ) (y : ColumnVector n) :
    ∃ x : RowVector n, rowVectorTranspose x = y := by
  first
  | exact _root_.columnVector_exists_as_transpose
  | solve | apply _root_.columnVector_exists_as_transpose <;> assumption

#print axioms recovered_7

def recovered_8 (n : ℕ) (j : Fin n) : RowVector n :=
  fun _ i => if i = j then 1 else 0

/-  Every row vector in `ℝ^n` is the sum of its coordinates times the standard
basis row vectors. -/

example : @recovered_8 = @_root_.standardBasisRowVector := rfl
#print axioms recovered_8

theorem recovered_9 (n : ℕ) (x : RowVector n) :
    x = ∑ j : Fin n, (x 0 j) • standardBasisRowVector n j := by
  first
  | exact _root_.rowVector_eq_sum_standardBasisRowVector
  | solve | apply _root_.rowVector_eq_sum_standardBasisRowVector <;> assumption

#print axioms recovered_9

theorem recovered_10 (n : ℕ) (x : RowVector n) :
    rowVectorTranspose x =
      ∑ j : Fin n, (x 0 j) • rowVectorTranspose (standardBasisRowVector n j) := by
  first
  | exact _root_.rowVectorTranspose_eq_sum_standardBasisTranspose
  | solve | apply _root_.rowVectorTranspose_eq_sum_standardBasisTranspose <;> assumption

#print axioms recovered_10

def recovered_11 {n m : ℕ} (T : (Fin n → ℝ) → (Fin m → ℝ)) : Prop :=
  (∀ x y : Fin n → ℝ, T (x + y) = T x + T y) ∧
    ∀ (c : ℝ) (x : Fin n → ℝ), T (c • x) = c • T x

/-  Definition 6.5 (Matrices): for positive natural numbers `m, n`, an `m × n`
matrix over a set `S` is a family `A = (a i j)` of elements of `S` indexed by
`i : Fin m` and `j : Fin n`. A `1 × n` matrix is an `n`-dimensional row vector,
and an `n × 1` matrix is an `n`-dimensional column vector. -/

example : @recovered_11 = @_root_.IsLinearTransformation := rfl
#print axioms recovered_11

abbrev recovered_12 (S : Type*) (m n : ℕ+) := Matrix (Fin m) (Fin n) S

/-  Definition 6.6 (Matrix product): for `m n p : ℕ`, if `A` is an `m × n`
matrix and `B` is an `n × p` matrix (over `ℝ`), then `matrixProduct A B` is the
`m × p` matrix with entries `(matrixProduct A B) i k = ∑ j : Fin n, A i j * B j k`.
In particular, when `p = 1`, this gives matrix-column-vector multiplication
`(A xᵀ) i = ∑ j : Fin n, A i j * xᵀ j 0`. -/

example : @recovered_12 = @_root_.MatrixOver := rfl
#print axioms recovered_12

abbrev recovered_13 {m n p : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (B : Matrix (Fin n) (Fin p) ℝ) :
    Matrix (Fin m) (Fin p) ℝ :=
  A * B

/-  Helper for Lemma 6.2: convert `IsLinearTransformation` to a mathlib `LinearMap`. -/

example : @recovered_13 = @_root_.matrixProduct := rfl
#print axioms recovered_13

def recovered_14 {n m : ℕ}
    (T : (Fin n → ℝ) → (Fin m → ℝ)) (hT : IsLinearTransformation T) :
    (Fin n → ℝ) →ₗ[ℝ] (Fin m → ℝ) :=
  {
    toFun := T
    map_add' := hT.1
    map_smul' := hT.2
  }

/-  Helper for Lemma 6.2: the matrix from `LinearMap.toMatrix'` represents `T`. -/

example : @recovered_14 = @_root_.helperForLemma_6_2_linearMapFromIsLinearTransformation := rfl
#print axioms recovered_14

lemma recovered_15 {n m : ℕ}
    (T : (Fin n → ℝ) → (Fin m → ℝ)) (hT : IsLinearTransformation T) :
    ∀ x : Fin n → ℝ,
      T x =
        Matrix.mulVec
          (LinearMap.toMatrix'
            (helperForLemma_6_2_linearMapFromIsLinearTransformation T hT)) x := by
  first
  | exact _root_.helperForLemma_6_2_matrixCandidateRepresentsT
  | solve | apply _root_.helperForLemma_6_2_matrixCandidateRepresentsT <;> assumption

#print axioms recovered_15

lemma recovered_16 {n m : ℕ}
    (T : (Fin n → ℝ) → (Fin m → ℝ)) (hT : IsLinearTransformation T)
    (B : Matrix (Fin m) (Fin n) ℝ)
    (hB : ∀ x : Fin n → ℝ, T x = Matrix.mulVec B x) :
    Matrix.toLin' B =
      helperForLemma_6_2_linearMapFromIsLinearTransformation T hT := by
  first
  | exact _root_.helperForLemma_6_2_toLin_eq_of_representsT
  | solve | apply _root_.helperForLemma_6_2_toLin_eq_of_representsT <;> assumption

#print axioms recovered_16

lemma recovered_17 {n m : ℕ}
    (T : (Fin n → ℝ) → (Fin m → ℝ)) (hT : IsLinearTransformation T)
    (B : Matrix (Fin m) (Fin n) ℝ)
    (hB : ∀ x : Fin n → ℝ, T x = Matrix.mulVec B x) :
    B =
      LinearMap.toMatrix'
        (helperForLemma_6_2_linearMapFromIsLinearTransformation T hT) := by
  first
  | exact _root_.helperForLemma_6_2_representation_unique
  | solve | apply _root_.helperForLemma_6_2_representation_unique <;> assumption

#print axioms recovered_17

theorem recovered_18 {n m : ℕ}
    (T : (Fin n → ℝ) → (Fin m → ℝ)) (hT : IsLinearTransformation T) :
    ∃! A : Matrix (Fin m) (Fin n) ℝ, ∀ x : Fin n → ℝ, T x = Matrix.mulVec A x := by
  first
  | exact _root_.linearTransformation_existsUnique_matrixRepresentation
  | solve | apply _root_.linearTransformation_existsUnique_matrixRepresentation <;> assumption

#print axioms recovered_18

theorem recovered_19 {𝔽 : Type*} [Field 𝔽]
    {m n p : ℕ} (A : Matrix (Fin m) (Fin n) 𝔽) (B : Matrix (Fin n) (Fin p) 𝔽) :
    (Matrix.mulVecLin A).comp (Matrix.mulVecLin B) = Matrix.mulVecLin (A * B) := by
  first
  | exact _root_.leftMultiplication_comp_eq_leftMultiplication_mul
  | solve | apply _root_.leftMultiplication_comp_eq_leftMultiplication_mul <;> assumption

#print axioms recovered_19

lemma recovered_20 (n : ℕ) (a : ℝ)
    (x y : Fin n → ℝ) :
    a • (x + y) = a • x + a • y := by
  first
  | exact _root_.helperForProposition_6_1_fixedScalar_add
  | solve | apply _root_.helperForProposition_6_1_fixedScalar_add <;> assumption

#print axioms recovered_20

lemma recovered_21 (n : ℕ) (a c : ℝ)
    (x : Fin n → ℝ) :
    a • (c • x) = c • (a • x) := by
  first
  | exact _root_.helperForProposition_6_1_fixedScalar_smul
  | solve | apply _root_.helperForProposition_6_1_fixedScalar_smul <;> assumption

#print axioms recovered_21

lemma recovered_22 (n : ℕ) (a : ℝ) :
    IsLinearTransformation (fun x : Fin n → ℝ => a • x) := by
  first
  | exact _root_.helperForProposition_6_1_fixedScalar_isLinear
  | solve | apply _root_.helperForProposition_6_1_fixedScalar_isLinear <;> assumption

#print axioms recovered_22

theorem recovered_23 :
    IsLinearTransformation (fun x : Fin 3 → ℝ => (5 : ℝ) • x) := by
  first
  | exact _root_.t1_isLinearTransformation
  | solve | apply _root_.t1_isLinearTransformation <;> assumption

#print axioms recovered_23

lemma recovered_24 (x y : Fin 2 → ℝ) :
    (fun z : Fin 2 → ℝ => ![-z 1, z 0]) (x + y) =
      (fun z : Fin 2 → ℝ => ![-z 1, z 0]) x +
        (fun z : Fin 2 → ℝ => ![-z 1, z 0]) y := by
  first
  | exact _root_.helperForProposition_6_2_rotate_add
  | solve | apply _root_.helperForProposition_6_2_rotate_add <;> assumption

#print axioms recovered_24

lemma recovered_25 (c : ℝ) (x : Fin 2 → ℝ) :
    (fun z : Fin 2 → ℝ => ![-z 1, z 0]) (c • x) =
      c • (fun z : Fin 2 → ℝ => ![-z 1, z 0]) x := by
  first
  | exact _root_.helperForProposition_6_2_rotate_smul
  | solve | apply _root_.helperForProposition_6_2_rotate_smul <;> assumption

#print axioms recovered_25

theorem recovered_26 :
    IsLinearTransformation (fun x : Fin 2 → ℝ => ![-x 1, x 0]) := by
  first
  | exact _root_.t2_rotatePiOverTwo_isLinearTransformation
  | solve | apply _root_.t2_rotatePiOverTwo_isLinearTransformation <;> assumption

#print axioms recovered_26

lemma recovered_27 (x y : Fin 3 → ℝ) :
    (fun z : Fin 3 → ℝ => ![z 0, z 1]) (x + y) =
      (fun z : Fin 3 → ℝ => ![z 0, z 1]) x +
        (fun z : Fin 3 → ℝ => ![z 0, z 1]) y := by
  first
  | exact _root_.helperForProposition_6_3_dropThird_add
  | solve | apply _root_.helperForProposition_6_3_dropThird_add <;> assumption

#print axioms recovered_27

lemma recovered_28 (c : ℝ) (x : Fin 3 → ℝ) :
    (fun z : Fin 3 → ℝ => ![z 0, z 1]) (c • x) =
      c • (fun z : Fin 3 → ℝ => ![z 0, z 1]) x := by
  first
  | exact _root_.helperForProposition_6_3_dropThird_smul
  | solve | apply _root_.helperForProposition_6_3_dropThird_smul <;> assumption

#print axioms recovered_28

theorem recovered_29 :
    IsLinearTransformation (fun x : Fin 3 → ℝ => ![x 0, x 1]) := by
  first
  | exact _root_.t3_dropThirdCoordinate_isLinearTransformation
  | solve | apply _root_.t3_dropThirdCoordinate_isLinearTransformation <;> assumption

#print axioms recovered_29

lemma recovered_30 (x y : Fin 2 → ℝ) :
    (fun z : Fin 2 → ℝ => ![z 0, z 1, 0]) (x + y) =
      (fun z : Fin 2 → ℝ => ![z 0, z 1, 0]) x +
        (fun z : Fin 2 → ℝ => ![z 0, z 1, 0]) y := by
  first
  | exact _root_.helperForProposition_6_4_embed_add
  | solve | apply _root_.helperForProposition_6_4_embed_add <;> assumption

#print axioms recovered_30

lemma recovered_31 (c : ℝ) (x : Fin 2 → ℝ) :
    (fun z : Fin 2 → ℝ => ![z 0, z 1, 0]) (c • x) =
      c • (fun z : Fin 2 → ℝ => ![z 0, z 1, 0]) x := by
  first
  | exact _root_.helperForProposition_6_4_embed_smul
  | solve | apply _root_.helperForProposition_6_4_embed_smul <;> assumption

#print axioms recovered_31

lemma recovered_32 :
    IsLinearTransformation (fun x : Fin 2 → ℝ => ![x 0, x 1, 0]) := by
  first
  | exact _root_.helperForProposition_6_4_embed_isLinear
  | solve | apply _root_.helperForProposition_6_4_embed_isLinear <;> assumption

#print axioms recovered_32

theorem recovered_33 :
    IsLinearTransformation (fun x : Fin 2 → ℝ => ![x 0, x 1, 0]) := by
  first
  | exact _root_.t4_embedInThreeSpace_isLinearTransformation
  | solve | apply _root_.t4_embedInThreeSpace_isLinearTransformation <;> assumption

#print axioms recovered_33

lemma recovered_34 (n : ℕ) (x y : Fin n → ℝ) :
    (fun z : Fin n → ℝ => z) (x + y) =
      (fun z : Fin n → ℝ => z) x + (fun z : Fin n → ℝ => z) y := by
  first
  | exact _root_.helperForProposition_6_5_identity_add
  | solve | apply _root_.helperForProposition_6_5_identity_add <;> assumption

#print axioms recovered_34

lemma recovered_35 (n : ℕ) (c : ℝ) (x : Fin n → ℝ) :
    (fun z : Fin n → ℝ => z) (c • x) =
      c • (fun z : Fin n → ℝ => z) x := by
  first
  | exact _root_.helperForProposition_6_5_identity_smul
  | solve | apply _root_.helperForProposition_6_5_identity_smul <;> assumption

#print axioms recovered_35

lemma recovered_36 (n : ℕ) :
    IsLinearTransformation (fun x : Fin n → ℝ => x) := by
  first
  | exact _root_.helperForProposition_6_5_identity_isLinear
  | solve | apply _root_.helperForProposition_6_5_identity_isLinear <;> assumption

#print axioms recovered_36

theorem recovered_37 (n : ℕ) :
    IsLinearTransformation (fun x : Fin n → ℝ => x) := by
  first
  | exact _root_.identityMap_isLinearTransformation
  | solve | apply _root_.identityMap_isLinearTransformation <;> assumption

#print axioms recovered_37

theorem recovered_38 {p n m : ℕ}
    (T : (Fin n → ℝ) → (Fin m → ℝ)) (S : (Fin p → ℝ) → (Fin n → ℝ))
    (hT : IsLinearTransformation T) (hS : IsLinearTransformation S) :
    IsLinearTransformation (fun x : Fin p → ℝ => T (S x)) := by
  first
  | exact _root_.composition_isLinearTransformation
  | solve | apply _root_.composition_isLinearTransformation <;> assumption

#print axioms recovered_38

lemma recovered_39 {n m : ℕ}
    (T : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖T x‖ ≤ ‖LinearMap.toContinuousLinearMap T‖ * ‖x‖ := by
  first
  | exact _root_.helperForProposition_6_7_bound_by_opNorm
  | solve | apply _root_.helperForProposition_6_7_bound_by_opNorm <;> assumption

#print axioms recovered_39

lemma recovered_40 {n m : ℕ}
    (T : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖T x‖ ≤ (‖LinearMap.toContinuousLinearMap T‖ + 1) * ‖x‖ := by
  first
  | exact _root_.helperForProposition_6_7_bound_by_opNormPlusOne
  | solve | apply _root_.helperForProposition_6_7_bound_by_opNormPlusOne <;> assumption

#print axioms recovered_40

lemma recovered_41 {n m : ℕ}
    (T : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m)) :
    0 < ‖LinearMap.toContinuousLinearMap T‖ + 1 := by
  first
  | exact _root_.helperForProposition_6_7_positive_constant
  | solve | apply _root_.helperForProposition_6_7_positive_constant <;> assumption

#print axioms recovered_41

lemma recovered_42 {n m : ℕ}
    (T : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m)) :
    Continuous (fun x : EuclideanSpace ℝ (Fin n) => T x) := by
  first
  | exact _root_.helperForProposition_6_7_continuous_apply
  | solve | apply _root_.helperForProposition_6_7_continuous_apply <;> assumption

#print axioms recovered_42

theorem recovered_43 {n m : ℕ}
    (T : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m)) :
    ∃ M > 0,
      (∀ x : EuclideanSpace ℝ (Fin n), ‖T x‖ ≤ M * ‖x‖) ∧
        Continuous (fun x : EuclideanSpace ℝ (Fin n) => T x) := by
  first
  | exact _root_.linearTransformation_exists_pos_bound_and_continuous
  | solve | apply _root_.linearTransformation_exists_pos_bound_and_continuous <;> assumption

#print axioms recovered_43
end Section01
end Chap06



end Recovery_F_0fb36543a79529113c2f1d56
