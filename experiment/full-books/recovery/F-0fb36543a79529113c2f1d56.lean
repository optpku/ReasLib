import Lean
import Mathlib
import Analysis2_Tao_2022.Chap06.section01
import ReasLib.Analysis.Normed.LinearMap
import ReasLib.LinearAlgebra.LinearMap
import ReasLib.LinearAlgebra.Matrix.Representation
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_0fb36543a79529113c2f1d56



section Chap06
section Section01

                                                                                  
                                                                    
                                                                               
                        

abbrev recovered_0 (n : ℕ) : Type := Matrix (Fin 1) (Fin n) ℝ

                                                                               

theorem recovered_owner_equation_0 (n : ℕ) : recovered_0 (n := n) = (_root_.Matrix (Fin 1) (Fin n) ℝ) := by rfl
#print axioms recovered_owner_equation_0
#print axioms recovered_0
abbrev RowVector (n : ℕ) : Type := Matrix (Fin 1) (Fin n) ℝ

                                                                               

lemma recovered_1 (n : ℕ) :
    ∀ x y z : Fin n → ℝ,
      x + y = y + x ∧
        (x + y) + z = x + (y + z) ∧
          x + 0 = x ∧
            0 + x = x ∧
              x + (-x) = 0 ∧
                (-x) + x = 0 := by
  intro x y z
  constructor
  · simpa using add_comm x y
  constructor
  · simpa using add_assoc x y z
  constructor
  · simpa using add_zero x
  constructor
  · simpa using zero_add x
  constructor
  · simpa using add_neg_cancel x
  · simpa using neg_add_cancel x
#print axioms recovered_1
alias «helperForLemma_6_1_additiveGroupIdentities» := recovered_1

lemma recovered_2 (n : ℕ) :
    ∀ x : Fin n → ℝ, ∀ c d : ℝ,
      (c * d) • x = c • (d • x) ∧
        (1 : ℝ) • x = x := by
  intro x c d
  constructor
  · simpa using mul_smul c d x
  · simpa using one_smul ℝ x
#print axioms recovered_2
alias «helperForLemma_6_1_scalarAssociativityUnit» := recovered_2

lemma recovered_3 (n : ℕ) :
    ∀ x y : Fin n → ℝ, ∀ c d : ℝ,
      c • (x + y) = c • x + c • y ∧
        (c + d) • x = c • x + d • x := by
  intro x y c d
  constructor
  · simpa using smul_add c x y
  · simpa using add_smul c d x
#print axioms recovered_3
alias «helperForLemma_6_1_scalarDistributivity» := recovered_3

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
  | exact _root_.rowVector_real_vector_space_identities (n := n)
  | solve | apply _root_.rowVector_real_vector_space_identities <;> assumption
  | solve | symm; apply _root_.rowVector_real_vector_space_identities <;> assumption

#print axioms recovered_4
alias «rowVector_real_vector_space_identities» := recovered_4

abbrev recovered_5 (n : ℕ) : Type := Matrix (Fin n) (Fin 1) ℝ

                                                            
                                                                                
                                                                              
                                                   

theorem recovered_owner_equation_5 (n : ℕ) : recovered_5 (n := n) = (_root_.Matrix (Fin n) (Fin 1) ℝ) := by rfl
#print axioms recovered_owner_equation_5
#print axioms recovered_5
abbrev ColumnVector (n : ℕ) : Type := Matrix (Fin n) (Fin 1) ℝ

                                                            
                                                                                
                                                                              
                                                   

def recovered_6 {n : ℕ} (x : RowVector n) : ColumnVector n := Matrix.transpose x

                                                                            

example : @recovered_6 = (by first | exact @_root_.Matrix.transpose | (apply _root_.Matrix.transpose <;> assumption) | (intros; apply _root_.Matrix.transpose <;> assumption)) := rfl
#print axioms recovered_6
abbrev rowVectorTranspose {n : ℕ} (x : RowVector n) : ColumnVector n := Matrix.transpose x

                                                                            

lemma recovered_7 (n : ℕ) (y : ColumnVector n) :
    ∃ x : RowVector n, rowVectorTranspose x = y := by
  refine ⟨Matrix.transpose y, ?_⟩
  simpa [rowVectorTranspose] using Matrix.transpose_transpose y
#print axioms recovered_7
alias «columnVector_exists_as_transpose» := recovered_7

def recovered_8 (n : ℕ) (j : Fin n) : RowVector n :=
  fun _ i => if i = j then 1 else 0

                                                                              
                     

theorem recovered_owner_equation_8 (n : ℕ) (j : Fin n) : recovered_8 (n := n) (j := j) = (_root_.Matrix.single (0 : Fin 1) j (1 : ℝ)) := by ext i k; fin_cases i; simp [recovered_8, Matrix.single, eq_comm]
#print axioms recovered_owner_equation_8
#print axioms recovered_8
abbrev standardBasisRowVector (n : ℕ) (j : Fin n) : RowVector n :=
  fun _ i => if i = j then 1 else 0

                                                                              
                     

theorem recovered_9 (n : ℕ) (x : RowVector n) :
    x = ∑ j : Fin n, (x 0 j) • standardBasisRowVector n j := by
  ext r i
  fin_cases r
  simp [Matrix.sum_apply, standardBasisRowVector]
#print axioms recovered_9
alias «rowVector_eq_sum_standardBasisRowVector» := recovered_9

theorem recovered_10 (n : ℕ) (x : RowVector n) :
    rowVectorTranspose x =
      ∑ j : Fin n, (x 0 j) • rowVectorTranspose (standardBasisRowVector n j) := by
  simpa [rowVectorTranspose, Matrix.transpose_sum] using
    congrArg Matrix.transpose (rowVector_eq_sum_standardBasisRowVector n x)
#print axioms recovered_10
alias «rowVectorTranspose_eq_sum_standardBasisTranspose» := recovered_10

def recovered_11 {n m : ℕ} (T : (Fin n → ℝ) → (Fin m → ℝ)) : Prop :=
  (∀ x y : Fin n → ℝ, T (x + y) = T x + T y) ∧
    ∀ (c : ℝ) (x : Fin n → ℝ), T (c • x) = c • T x

                                                                              
                                                                             
                                                                               
                                                             

theorem recovered_owner_equation_11 {n m : ℕ} (T : (Fin n → ℝ) → (Fin m → ℝ)) : recovered_11 (n := n) (m := m) (T := T) = (_root_.IsLinearMap ℝ T) := by
  apply propext
  constructor
  · rintro ⟨ha, hs⟩; exact ⟨ha, hs⟩
  · intro h; exact ⟨h.map_add, h.map_smul⟩
#print axioms recovered_owner_equation_11
#print axioms recovered_11
abbrev IsLinearTransformation {n m : ℕ} (T : (Fin n → ℝ) → (Fin m → ℝ)) : Prop :=
  (∀ x y : Fin n → ℝ, T (x + y) = T x + T y) ∧
    ∀ (c : ℝ) (x : Fin n → ℝ), T (c • x) = c • T x

                                                                              
                                                                             
                                                                               
                                                             

abbrev recovered_12 (S : Type*) (m n : ℕ+) := Matrix (Fin m) (Fin n) S

                                                                          
                                                                               
                                                                                   
                                                                           
                                            

theorem recovered_owner_equation_12 (S : Type*) (m n : ℕ+) : recovered_12 (S := S) (m := m) (n := n) = (_root_.Matrix (Fin m) (Fin n) S) := by rfl
#print axioms recovered_owner_equation_12
#print axioms recovered_12
abbrev MatrixOver (S : Type*) (m n : ℕ+) := Matrix (Fin m) (Fin n) S

                                                                          
                                                                               
                                                                                   
                                                                           
                                            

abbrev recovered_13 {m n p : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (B : Matrix (Fin n) (Fin p) ℝ) :
    Matrix (Fin m) (Fin p) ℝ :=
  A * B

                                                                                       

theorem recovered_owner_equation_13 {m n p : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (B : Matrix (Fin n) (Fin p) ℝ) : recovered_13 (m := m) (n := n) (p := p) (A := A) (B := B) = (_root_.HMul.hMul A B) := by rfl
#print axioms recovered_owner_equation_13
#print axioms recovered_13
abbrev matrixProduct {m n p : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (B : Matrix (Fin n) (Fin p) ℝ) :
    Matrix (Fin m) (Fin p) ℝ :=
  A * B

                                                                                       

def recovered_14 {n m : ℕ}
    (T : (Fin n → ℝ) → (Fin m → ℝ)) (hT : IsLinearTransformation T) :
    (Fin n → ℝ) →ₗ[ℝ] (Fin m → ℝ) :=
  {
    toFun := T
    map_add' := hT.1
    map_smul' := hT.2
  }

                                                                                  

theorem recovered_owner_equation_14 {n m : ℕ} (T : (Fin n → ℝ) → (Fin m → ℝ)) (hT : IsLinearTransformation T) : recovered_14 (n := n) (m := m) (T := T) (hT := hT) = (_root_.IsLinearMap.mk' T ⟨hT.1,hT.2⟩) := by rfl
#print axioms recovered_owner_equation_14
#print axioms recovered_14
abbrev helperForLemma_6_2_linearMapFromIsLinearTransformation {n m : ℕ}
    (T : (Fin n → ℝ) → (Fin m → ℝ)) (hT : IsLinearTransformation T) :
    (Fin n → ℝ) →ₗ[ℝ] (Fin m → ℝ) :=
  {
    toFun := T
    map_add' := hT.1
    map_smul' := hT.2
  }

                                                                                  

lemma recovered_15 {n m : ℕ}
    (T : (Fin n → ℝ) → (Fin m → ℝ)) (hT : IsLinearTransformation T) :
    ∀ x : Fin n → ℝ,
      T x =
        Matrix.mulVec
          (LinearMap.toMatrix'
            (helperForLemma_6_2_linearMapFromIsLinearTransformation T hT)) x := by
  intro x
  have hMulVec :
      Matrix.mulVec
          (LinearMap.toMatrix'
            (helperForLemma_6_2_linearMapFromIsLinearTransformation T hT)) x =
        helperForLemma_6_2_linearMapFromIsLinearTransformation T hT x := by
    simpa using
      (LinearMap.toMatrix'_mulVec
        (helperForLemma_6_2_linearMapFromIsLinearTransformation T hT) x)
  calc
    T x = helperForLemma_6_2_linearMapFromIsLinearTransformation T hT x := rfl
    _ =
        Matrix.mulVec
          (LinearMap.toMatrix'
            (helperForLemma_6_2_linearMapFromIsLinearTransformation T hT)) x := by
          simpa using hMulVec.symm
#print axioms recovered_15
alias «helperForLemma_6_2_matrixCandidateRepresentsT» := recovered_15

lemma recovered_16 {n m : ℕ}
    (T : (Fin n → ℝ) → (Fin m → ℝ)) (hT : IsLinearTransformation T)
    (B : Matrix (Fin m) (Fin n) ℝ)
    (hB : ∀ x : Fin n → ℝ, T x = Matrix.mulVec B x) :
    Matrix.toLin' B =
      helperForLemma_6_2_linearMapFromIsLinearTransformation T hT := by
  apply LinearMap.ext
  intro x
  calc
    (Matrix.toLin' B) x = Matrix.mulVec B x := by
      simp [Matrix.toLin'_apply]
    _ = T x := by
      exact (hB x).symm
    _ = helperForLemma_6_2_linearMapFromIsLinearTransformation T hT x := rfl
#print axioms recovered_16
alias «helperForLemma_6_2_toLin_eq_of_representsT» := recovered_16

lemma recovered_17 {n m : ℕ}
    (T : (Fin n → ℝ) → (Fin m → ℝ)) (hT : IsLinearTransformation T)
    (B : Matrix (Fin m) (Fin n) ℝ)
    (hB : ∀ x : Fin n → ℝ, T x = Matrix.mulVec B x) :
    B =
      LinearMap.toMatrix'
        (helperForLemma_6_2_linearMapFromIsLinearTransformation T hT) := by
  have hToLinB :
      Matrix.toLin' B =
        helperForLemma_6_2_linearMapFromIsLinearTransformation T hT :=
    helperForLemma_6_2_toLin_eq_of_representsT T hT B hB
  have hToLinA :
      Matrix.toLin'
          (LinearMap.toMatrix'
            (helperForLemma_6_2_linearMapFromIsLinearTransformation T hT)) =
        helperForLemma_6_2_linearMapFromIsLinearTransformation T hT := by
    simpa using
      (Matrix.toLin'_toMatrix'
        (helperForLemma_6_2_linearMapFromIsLinearTransformation T hT))
  have hEqToLin :
      Matrix.toLin' B =
        Matrix.toLin'
          (LinearMap.toMatrix'
            (helperForLemma_6_2_linearMapFromIsLinearTransformation T hT)) := by
    calc
      Matrix.toLin' B =
          helperForLemma_6_2_linearMapFromIsLinearTransformation T hT :=
        hToLinB
      _ =
          Matrix.toLin'
            (LinearMap.toMatrix'
              (helperForLemma_6_2_linearMapFromIsLinearTransformation T hT)) := by
          exact hToLinA.symm
  exact (Matrix.toLin').injective hEqToLin
#print axioms recovered_17
alias «helperForLemma_6_2_representation_unique» := recovered_17

theorem recovered_18 {n m : ℕ}
    (T : (Fin n → ℝ) → (Fin m → ℝ)) (hT : IsLinearTransformation T) :
    ∃! A : Matrix (Fin m) (Fin n) ℝ, ∀ x : Fin n → ℝ, T x = Matrix.mulVec A x := by
  refine ⟨
    LinearMap.toMatrix' (helperForLemma_6_2_linearMapFromIsLinearTransformation T hT),
    ?_,
    ?_
  ⟩
  · exact helperForLemma_6_2_matrixCandidateRepresentsT T hT
  · intro B hB
    exact helperForLemma_6_2_representation_unique T hT B hB
#print axioms recovered_18
alias «linearTransformation_existsUnique_matrixRepresentation» := recovered_18

theorem recovered_19 {𝔽 : Type*} [Field 𝔽]
    {m n p : ℕ} (A : Matrix (Fin m) (Fin n) 𝔽) (B : Matrix (Fin n) (Fin p) 𝔽) :
    (Matrix.mulVecLin A).comp (Matrix.mulVecLin B) = Matrix.mulVecLin (A * B) := by
  first
  | exact _root_.Matrix.mulVecLin_mul
  | exact _root_.Matrix.mulVecLin_mul (𝔽 := 𝔽) (m := m) (n := n) (p := p) (A := A) (B := B)
  | solve | apply _root_.Matrix.mulVecLin_mul <;> assumption
  | solve | symm; apply _root_.Matrix.mulVecLin_mul <;> assumption

#print axioms recovered_19
alias «leftMultiplication_comp_eq_leftMultiplication_mul» := recovered_19

lemma recovered_20 (n : ℕ) (a : ℝ)
    (x y : Fin n → ℝ) :
    a • (x + y) = a • x + a • y := by
  first
  | exact _root_.smul_add
  | exact _root_.smul_add (n := n) (a := a) (x := x) (y := y)
  | solve | apply _root_.smul_add <;> assumption
  | solve | symm; apply _root_.smul_add <;> assumption

#print axioms recovered_20
alias «helperForProposition_6_1_fixedScalar_add» := recovered_20

lemma recovered_21 (n : ℕ) (a c : ℝ)
    (x : Fin n → ℝ) :
    a • (c • x) = c • (a • x) := by
  calc
    a • (c • x) = (a * c) • x := by simpa [smul_smul]
    _ = (c * a) • x := by rw [mul_comm]
    _ = c • (a • x) := by simpa [smul_smul]
#print axioms recovered_21
alias «helperForProposition_6_1_fixedScalar_smul» := recovered_21

lemma recovered_22 (n : ℕ) (a : ℝ) :
    IsLinearTransformation (fun x : Fin n → ℝ => a • x) := by
  constructor
  · intro x y
    exact helperForProposition_6_1_fixedScalar_add n a x y
  · intro c x
    exact helperForProposition_6_1_fixedScalar_smul n a c x
#print axioms recovered_22
alias «helperForProposition_6_1_fixedScalar_isLinear» := recovered_22

theorem recovered_23 :
    IsLinearTransformation (fun x : Fin 3 → ℝ => (5 : ℝ) • x) := by
  simpa using helperForProposition_6_1_fixedScalar_isLinear 3 (5 : ℝ)
#print axioms recovered_23
alias «t1_isLinearTransformation» := recovered_23

lemma recovered_24 (x y : Fin 2 → ℝ) :
    (fun z : Fin 2 → ℝ => ![-z 1, z 0]) (x + y) =
      (fun z : Fin 2 → ℝ => ![-z 1, z 0]) x +
        (fun z : Fin 2 → ℝ => ![-z 1, z 0]) y := by
  ext i
  fin_cases i <;> simp [add_comm, add_left_comm, add_assoc]
#print axioms recovered_24
alias «helperForProposition_6_2_rotate_add» := recovered_24

lemma recovered_25 (c : ℝ) (x : Fin 2 → ℝ) :
    (fun z : Fin 2 → ℝ => ![-z 1, z 0]) (c • x) =
      c • (fun z : Fin 2 → ℝ => ![-z 1, z 0]) x := by
  ext i
  fin_cases i <;> simp
#print axioms recovered_25
alias «helperForProposition_6_2_rotate_smul» := recovered_25

theorem recovered_26 :
    IsLinearTransformation (fun x : Fin 2 → ℝ => ![-x 1, x 0]) := by
  constructor
  · intro x y
    exact helperForProposition_6_2_rotate_add x y
  · intro c x
    exact helperForProposition_6_2_rotate_smul c x
#print axioms recovered_26
alias «t2_rotatePiOverTwo_isLinearTransformation» := recovered_26

lemma recovered_27 (x y : Fin 3 → ℝ) :
    (fun z : Fin 3 → ℝ => ![z 0, z 1]) (x + y) =
      (fun z : Fin 3 → ℝ => ![z 0, z 1]) x +
        (fun z : Fin 3 → ℝ => ![z 0, z 1]) y := by
  ext i
  fin_cases i <;> simp
#print axioms recovered_27
alias «helperForProposition_6_3_dropThird_add» := recovered_27

lemma recovered_28 (c : ℝ) (x : Fin 3 → ℝ) :
    (fun z : Fin 3 → ℝ => ![z 0, z 1]) (c • x) =
      c • (fun z : Fin 3 → ℝ => ![z 0, z 1]) x := by
  ext i
  fin_cases i <;> simp
#print axioms recovered_28
alias «helperForProposition_6_3_dropThird_smul» := recovered_28

theorem recovered_29 :
    IsLinearTransformation (fun x : Fin 3 → ℝ => ![x 0, x 1]) := by
  constructor
  · intro x y
    exact helperForProposition_6_3_dropThird_add x y
  · intro c x
    exact helperForProposition_6_3_dropThird_smul c x
#print axioms recovered_29
alias «t3_dropThirdCoordinate_isLinearTransformation» := recovered_29

lemma recovered_30 (x y : Fin 2 → ℝ) :
    (fun z : Fin 2 → ℝ => ![z 0, z 1, 0]) (x + y) =
      (fun z : Fin 2 → ℝ => ![z 0, z 1, 0]) x +
        (fun z : Fin 2 → ℝ => ![z 0, z 1, 0]) y := by
  ext i
  fin_cases i <;> simp
#print axioms recovered_30
alias «helperForProposition_6_4_embed_add» := recovered_30

lemma recovered_31 (c : ℝ) (x : Fin 2 → ℝ) :
    (fun z : Fin 2 → ℝ => ![z 0, z 1, 0]) (c • x) =
      c • (fun z : Fin 2 → ℝ => ![z 0, z 1, 0]) x := by
  ext i
  fin_cases i <;> simp
#print axioms recovered_31
alias «helperForProposition_6_4_embed_smul» := recovered_31

lemma recovered_32 :
    IsLinearTransformation (fun x : Fin 2 → ℝ => ![x 0, x 1, 0]) := by
  constructor
  · intro x y
    exact helperForProposition_6_4_embed_add x y
  · intro c x
    exact helperForProposition_6_4_embed_smul c x
#print axioms recovered_32
alias «helperForProposition_6_4_embed_isLinear» := recovered_32

theorem recovered_33 :
    IsLinearTransformation (fun x : Fin 2 → ℝ => ![x 0, x 1, 0]) := by
  simpa using helperForProposition_6_4_embed_isLinear
#print axioms recovered_33
alias «t4_embedInThreeSpace_isLinearTransformation» := recovered_33

lemma recovered_34 (n : ℕ) (x y : Fin n → ℝ) :
    (fun z : Fin n → ℝ => z) (x + y) =
      (fun z : Fin n → ℝ => z) x + (fun z : Fin n → ℝ => z) y := by
  rfl
#print axioms recovered_34
alias «helperForProposition_6_5_identity_add» := recovered_34

lemma recovered_35 (n : ℕ) (c : ℝ) (x : Fin n → ℝ) :
    (fun z : Fin n → ℝ => z) (c • x) =
      c • (fun z : Fin n → ℝ => z) x := by
  rfl
#print axioms recovered_35
alias «helperForProposition_6_5_identity_smul» := recovered_35

lemma recovered_36 (n : ℕ) :
    IsLinearTransformation (fun x : Fin n → ℝ => x) := by
  constructor
  · intro x y
    exact helperForProposition_6_5_identity_add n x y
  · intro c x
    exact helperForProposition_6_5_identity_smul n c x
#print axioms recovered_36
alias «helperForProposition_6_5_identity_isLinear» := recovered_36

theorem recovered_37 (n : ℕ) :
    IsLinearTransformation (fun x : Fin n → ℝ => x) := by
  simpa using helperForProposition_6_5_identity_isLinear n
#print axioms recovered_37
alias «identityMap_isLinearTransformation» := recovered_37

theorem recovered_38 {p n m : ℕ}
    (T : (Fin n → ℝ) → (Fin m → ℝ)) (S : (Fin p → ℝ) → (Fin n → ℝ))
    (hT : IsLinearTransformation T) (hS : IsLinearTransformation S) :
    IsLinearTransformation (fun x : Fin p → ℝ => T (S x)) := by
  constructor
  · intro x y
    calc
      T (S (x + y)) = T (S x + S y) := by rw [hS.1 x y]
      _ = T (S x) + T (S y) := by rw [hT.1 (S x) (S y)]
  · intro c x
    calc
      T (S (c • x)) = T (c • S x) := by rw [hS.2 c x]
      _ = c • T (S x) := by rw [hT.2 c (S x)]
#print axioms recovered_38
alias «composition_isLinearTransformation» := recovered_38

lemma recovered_39 {n m : ℕ}
    (T : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖T x‖ ≤ ‖LinearMap.toContinuousLinearMap T‖ * ‖x‖ := by
  simpa using (LinearMap.toContinuousLinearMap T).le_opNorm x
#print axioms recovered_39
alias «helperForProposition_6_7_bound_by_opNorm» := recovered_39

lemma recovered_40 {n m : ℕ}
    (T : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖T x‖ ≤ (‖LinearMap.toContinuousLinearMap T‖ + 1) * ‖x‖ := by
  have hBound : ‖T x‖ ≤ ‖LinearMap.toContinuousLinearMap T‖ * ‖x‖ :=
    helperForProposition_6_7_bound_by_opNorm T x
  have hCoeff : ‖LinearMap.toContinuousLinearMap T‖ ≤
      ‖LinearMap.toContinuousLinearMap T‖ + 1 := by
    exact le_add_of_nonneg_right zero_le_one
  have hNormNonneg : 0 ≤ ‖x‖ := norm_nonneg x
  have hMul : ‖LinearMap.toContinuousLinearMap T‖ * ‖x‖ ≤
      (‖LinearMap.toContinuousLinearMap T‖ + 1) * ‖x‖ := by
    exact mul_le_mul_of_nonneg_right hCoeff hNormNonneg
  exact le_trans hBound hMul
#print axioms recovered_40
alias «helperForProposition_6_7_bound_by_opNormPlusOne» := recovered_40

lemma recovered_41 {n m : ℕ}
    (T : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m)) :
    0 < ‖LinearMap.toContinuousLinearMap T‖ + 1 := by
  exact add_pos_of_nonneg_of_pos (norm_nonneg (LinearMap.toContinuousLinearMap T))
    zero_lt_one
#print axioms recovered_41
alias «helperForProposition_6_7_positive_constant» := recovered_41

lemma recovered_42 {n m : ℕ}
    (T : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m)) :
    Continuous (fun x : EuclideanSpace ℝ (Fin n) => T x) := by
  first
  | exact _root_.LinearMap.continuous_of_finiteDimensional
  | exact _root_.LinearMap.continuous_of_finiteDimensional (n := n) (m := m) (T := T)
  | solve | apply _root_.LinearMap.continuous_of_finiteDimensional <;> assumption
  | solve | symm; apply _root_.LinearMap.continuous_of_finiteDimensional <;> assumption

#print axioms recovered_42
alias «helperForProposition_6_7_continuous_apply» := recovered_42

theorem recovered_43 {n m : ℕ}
    (T : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m)) :
    ∃ M > 0,
      (∀ x : EuclideanSpace ℝ (Fin n), ‖T x‖ ≤ M * ‖x‖) ∧
        Continuous (fun x : EuclideanSpace ℝ (Fin n) => T x) := by
  first
  | exact _root_.LinearMap.exists_pos_bound_and_continuous
  | exact _root_.LinearMap.exists_pos_bound_and_continuous (n := n) (m := m) (T := T)
  | solve | apply _root_.LinearMap.exists_pos_bound_and_continuous <;> assumption
  | solve | symm; apply _root_.LinearMap.exists_pos_bound_and_continuous <;> assumption

#print axioms recovered_43
alias «linearTransformation_exists_pos_bound_and_continuous» := recovered_43
end Section01
end Chap06



end Recovery_F_0fb36543a79529113c2f1d56
