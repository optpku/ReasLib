import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap07.Theorem_7_6
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Definition_2_6
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Definition_2_7
import FirstOrderMethodsOptimization_Beck_2017.Chap04.Theorem_4_1
import FirstOrderMethodsOptimization_Beck_2017.Chap04.Theorem_4_15
import FirstOrderMethodsOptimization_Beck_2017.Chap04.Theorem_4_2
import FirstOrderMethodsOptimization_Beck_2017.Chap07.Definition_7_15
import FirstOrderMethodsOptimization_Beck_2017.Chap07.Definition_7_8
import FirstOrderMethodsOptimization_Beck_2017.Chap07.Definition_7_9
import FirstOrderMethodsOptimization_Beck_2017.Chap07.Theorem_7_5
import FirstOrderMethodsOptimization_Beck_2017.Chap07.Theorem_7_9
import Mathlib.Data.List.OfFn
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_aca94f5ab5c3f0366c85424f

open Lean Elab Term in
elab "recoveryPrivate% " key:str : term => do
  let env ← getEnv
  let requested := key.getString
  let some (name, _) := env.constants.toList.find? (fun (name, _) => name.toString == requested)
    | throwError "Private proof was not found"
  Lean.Meta.mkConstWithFreshMVarLevels name














                                                                               

open Function Matrix
open InnerProductSpace
open scoped Function

noncomputable section

section

variable {m n : ℕ}

local notation "𝕄" => Matrix (Fin m) (Fin n) ℝ

                                                                         

local instance recovered_0 : NormedAddCommGroup 𝕄 :=
  Matrix.frobeniusNormedAddCommGroup

                                                                   

example : @recovered_0 = (by first | exact @_root_.theorem76FrobeniusNormedAddCommGroup | (apply _root_.theorem76FrobeniusNormedAddCommGroup <;> assumption) | (intros; apply _root_.theorem76FrobeniusNormedAddCommGroup <;> assumption)) := rfl
#print axioms recovered_0
noncomputable abbrev theorem76FrobeniusNormedAddCommGroup := @_root_.theorem76FrobeniusNormedAddCommGroup

local instance recovered_1 : NormedSpace ℝ 𝕄 :=
  Matrix.frobeniusNormedSpace

                                                                                  

example : @recovered_1 = (by first | exact @_root_.theorem76FrobeniusNormedSpace | (apply _root_.theorem76FrobeniusNormedSpace <;> assumption) | (intros; apply _root_.theorem76FrobeniusNormedSpace <;> assumption)) := rfl
#print axioms recovered_1
noncomputable abbrev theorem76FrobeniusNormedSpace := @_root_.theorem76FrobeniusNormedSpace

local instance recovered_2 : InnerProductSpace ℝ 𝕄 :=
  Matrix.frobeniusInnerProductSpace

                                                                                

example : @recovered_2 = (by first | exact @_root_.theorem76FrobeniusInnerProductSpace | (apply _root_.theorem76FrobeniusInnerProductSpace <;> assumption) | (intros; apply _root_.theorem76FrobeniusInnerProductSpace <;> assumption)) := rfl
#print axioms recovered_2
noncomputable abbrev theorem76FrobeniusInnerProductSpace := @_root_.theorem76FrobeniusInnerProductSpace

lemma recovered_3 :
    Continuous (rectangularDiagonalProfile : (Fin (min m n) → ℝ) → 𝕄) := by
  first
  | exact _root_.continuous_rectangularDiagonal
  | solve | apply _root_.continuous_rectangularDiagonal <;> assumption
  | solve | symm; apply _root_.continuous_rectangularDiagonal <;> assumption

#print axioms recovered_3
alias «continuous_rectangularDiagonal» := recovered_3

lemma recovered_4
    (x y : Fin (min m n) → ℝ) (t : ℝ) :
    rectangularDiagonalProfile (t • x + (1 - t) • y) =
      t • rectangularDiagonalProfile x + (1 - t) • rectangularDiagonalProfile y := by
  first
  | exact _root_.rectangularDiagonal_segment
  | exact _root_.rectangularDiagonal_segment (x := x) (y := y) (t := t)
  | solve | apply _root_.rectangularDiagonal_segment <;> assumption
  | solve | symm; apply _root_.rectangularDiagonal_segment <;> assumption

#print axioms recovered_4
alias «rectangularDiagonal_segment» := recovered_4

def recovered_5 (x : Fin (min m n) → ℝ) : Fin (min m n) → ℝ :=
  fun i ↦ if x i < 0 then -1 else 1

                                                                                           

example : @recovered_5 = (by first | exact @_root_.sign_pattern | (apply _root_.sign_pattern <;> assumption) | (intros; apply _root_.sign_pattern <;> assumption)) := rfl
#print axioms recovered_5
abbrev sign_pattern (x : Fin (min m n) → ℝ) : Fin (min m n) → ℝ :=
  fun i ↦ if x i < 0 then -1 else 1

                                                                                           

lemma recovered_6 (x : Fin (min m n) → ℝ) (i : Fin (min m n)) :
    |sign_pattern x i| = 1 := by
  first
  | exact _root_.abs_sign_pattern
  | exact _root_.abs_sign_pattern (x := x) (i := i)
  | solve | apply _root_.abs_sign_pattern <;> assumption
  | solve | symm; apply _root_.abs_sign_pattern <;> assumption

#print axioms recovered_6
alias «abs_sign_pattern» := recovered_6

lemma recovered_7 (x : Fin (min m n) → ℝ) (i : Fin (min m n)) :
    sign_pattern x i * |x i| = x i := by
  first
  | exact _root_.sign_pattern_mul_abs
  | exact _root_.sign_pattern_mul_abs (x := x) (i := i)
  | solve | apply _root_.sign_pattern_mul_abs <;> assumption
  | solve | symm; apply _root_.sign_pattern_mul_abs <;> assumption

#print axioms recovered_7
alias «sign_pattern_mul_abs» := recovered_7

private noncomputable def recovered_8
    (x : Fin (min m n) → ℝ) : Matrix.orthogonalGroup (Fin (min m n)) ℝ := by
  let s : Fin (min m n) → ℝ := sign_pattern x
  have hsq : ∀ i : Fin (min m n), s i * s i = 1 := by
    intro i
    by_cases hxi : x i < 0
    · simp [s, sign_pattern, hxi]
    · simp [s, sign_pattern, hxi]
  refine ⟨Matrix.diagonal s, ?_⟩
  refine (Matrix.mem_orthogonalGroup_iff (A := Matrix.diagonal s) (R := ℝ)).2 ?_
  calc
    Matrix.diagonal s * (Matrix.diagonal s)ᵀ = Matrix.diagonal s * Matrix.diagonal s := by
      simp
    _ = Matrix.diagonal (fun i ↦ s i * s i) := by
      rw [Matrix.diagonal_mul_diagonal]
    _ = 1 := by
      ext i j
      by_cases hij : i = j
      · subst hij
        simp [hsq]
      · simp [hij]

                                                                                         

example : @recovered_8 = (by first | exact @(recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap07.Theorem_7_6.0.signDiagonalOrthogonal") | (apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap07.Theorem_7_6.0.signDiagonalOrthogonal") <;> assumption) | (intros; apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap07.Theorem_7_6.0.signDiagonalOrthogonal") <;> assumption)) := rfl
#print axioms recovered_8
private noncomputable abbrev signDiagonalOrthogonal
    (x : Fin (min m n) → ℝ) : Matrix.orthogonalGroup (Fin (min m n)) ℝ := by
  let s : Fin (min m n) → ℝ := sign_pattern x
  have hsq : ∀ i : Fin (min m n), s i * s i = 1 := by
    intro i
    by_cases hxi : x i < 0
    · simp [s, sign_pattern, hxi]
    · simp [s, sign_pattern, hxi]
  refine ⟨Matrix.diagonal s, ?_⟩
  refine (Matrix.mem_orthogonalGroup_iff (A := Matrix.diagonal s) (R := ℝ)).2 ?_
  calc
    Matrix.diagonal s * (Matrix.diagonal s)ᵀ = Matrix.diagonal s * Matrix.diagonal s := by
      simp
    _ = Matrix.diagonal (fun i ↦ s i * s i) := by
      rw [Matrix.diagonal_mul_diagonal]
    _ = 1 := by
      ext i j
      by_cases hij : i = j
      · subst hij
        simp [hsq]
      · simp [hij]

                                                                                         

private lemma recovered_9
    (x z : Fin (min m n) → ℝ) :
    (((signDiagonalOrthogonal x : Matrix.orthogonalGroup (Fin (min m n)) ℝ) :
        Matrix (Fin (min m n)) (Fin (min m n)) ℝ)).mulVec z =
      fun i ↦ sign_pattern x i * z i := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap07.Theorem_7_6.0.signDiagonalOrthogonal_mulVec")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap07.Theorem_7_6.0.signDiagonalOrthogonal_mulVec") (x := x) (z := z)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap07.Theorem_7_6.0.signDiagonalOrthogonal_mulVec") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap07.Theorem_7_6.0.signDiagonalOrthogonal_mulVec") <;> assumption

#print axioms recovered_9
alias «signDiagonalOrthogonal_mulVec» := recovered_9

private def recovered_10
    (x : Fin (min m n) → ℝ) : Fin m → ℝ :=
  fun i ↦
    if h : i.1 < min m n then
      sign_pattern x ⟨i.1, h⟩
    else 1

                                                                                             
          

example : @recovered_10 = (by first | exact @(recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap07.Theorem_7_6.0.rectangularSignPattern") | (apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap07.Theorem_7_6.0.rectangularSignPattern") <;> assumption) | (intros; apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap07.Theorem_7_6.0.rectangularSignPattern") <;> assumption)) := rfl
#print axioms recovered_10
private abbrev rectangularSignPattern
    (x : Fin (min m n) → ℝ) : Fin m → ℝ :=
  fun i ↦
    if h : i.1 < min m n then
      sign_pattern x ⟨i.1, h⟩
    else 1

                                                                                             
          

private noncomputable def recovered_11
    (x : Fin (min m n) → ℝ) : Matrix.orthogonalGroup (Fin m) ℝ := by
  let s : Fin m → ℝ := rectangularSignPattern (m := m) (n := n) x
  have hsq : ∀ i : Fin m, s i * s i = 1 := by
    intro i
    by_cases hi : i.1 < min m n
    · have hcoord : sign_pattern x ⟨i.1, hi⟩ * sign_pattern x ⟨i.1, hi⟩ = 1 := by
                                                                    
        by_cases hneg : x ⟨i.1, hi⟩ < 0
        · simp [sign_pattern, hneg]
        · simp [sign_pattern, hneg]
      simpa [s, rectangularSignPattern, hi] using hcoord
    ·                                                                 
      simp [s, rectangularSignPattern, hi]
  refine ⟨Matrix.diagonal s, ?_⟩
  refine (Matrix.mem_orthogonalGroup_iff (A := Matrix.diagonal s) (R := ℝ)).2 ?_
  calc
    Matrix.diagonal s * (Matrix.diagonal s)ᵀ = Matrix.diagonal s * Matrix.diagonal s := by
      simp
    _ = Matrix.diagonal (fun i ↦ s i * s i) := by
      rw [Matrix.diagonal_mul_diagonal]
    _ = 1 := by
      ext i j
      by_cases hij : i = j
      · subst hij
        simp [hsq]
      · simp [hij]

                                                                                           
                                                                                            
                  

example : @recovered_11 = (by first | exact @(recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap07.Theorem_7_6.0.rectangularSignOrthogonal") | (apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap07.Theorem_7_6.0.rectangularSignOrthogonal") <;> assumption) | (intros; apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap07.Theorem_7_6.0.rectangularSignOrthogonal") <;> assumption)) := rfl
#print axioms recovered_11
private noncomputable abbrev rectangularSignOrthogonal
    (x : Fin (min m n) → ℝ) : Matrix.orthogonalGroup (Fin m) ℝ := by
  let s : Fin m → ℝ := rectangularSignPattern (m := m) (n := n) x
  have hsq : ∀ i : Fin m, s i * s i = 1 := by
    intro i
    by_cases hi : i.1 < min m n
    · have hcoord : sign_pattern x ⟨i.1, hi⟩ * sign_pattern x ⟨i.1, hi⟩ = 1 := by
                                                                    
        by_cases hneg : x ⟨i.1, hi⟩ < 0
        · simp [sign_pattern, hneg]
        · simp [sign_pattern, hneg]
      simpa [s, rectangularSignPattern, hi] using hcoord
    ·                                                                 
      simp [s, rectangularSignPattern, hi]
  refine ⟨Matrix.diagonal s, ?_⟩
  refine (Matrix.mem_orthogonalGroup_iff (A := Matrix.diagonal s) (R := ℝ)).2 ?_
  calc
    Matrix.diagonal s * (Matrix.diagonal s)ᵀ = Matrix.diagonal s * Matrix.diagonal s := by
      simp
    _ = Matrix.diagonal (fun i ↦ s i * s i) := by
      rw [Matrix.diagonal_mul_diagonal]
    _ = 1 := by
      ext i j
      by_cases hij : i = j
      · subst hij
        simp [hsq]
      · simp [hij]

                                                                                           
                                                                                            
                  

private lemma recovered_12
    (σ : Equiv.Perm (Fin (min m n))) (z : Fin (min m n) → ℝ) (i : Fin m) (j : Fin n) :
    let σm : Equiv.Perm (Fin m) :=
      σ.viaFintypeEmbedding (Fin.castLEEmb (Nat.min_le_left m n))
    let σn : Equiv.Perm (Fin n) :=
      σ.viaFintypeEmbedding (Fin.castLEEmb (Nat.min_le_right m n))
    (orthogonalRectangularDiagonalProfileMap
        (permutationOrthogonalMatrix σm) (permutationOrthogonalMatrix σn) z) i j =
      if h : i.1 = j.1 then z (σ ⟨i.1, Nat.lt_min.mpr ⟨i.2, h ▸ j.2⟩⟩) else 0 := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap07.Theorem_7_6.0.rectangularDiagonalProfile_perm_extension_apply")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap07.Theorem_7_6.0.rectangularDiagonalProfile_perm_extension_apply") (σ := σ) (z := z) (i := i) (j := j)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap07.Theorem_7_6.0.rectangularDiagonalProfile_perm_extension_apply") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap07.Theorem_7_6.0.rectangularDiagonalProfile_perm_extension_apply") <;> assumption

#print axioms recovered_12
alias «rectangularDiagonalProfile_perm_extension_apply» := recovered_12

private lemma recovered_13
    (σ : Equiv.Perm (Fin (min m n))) (z : Fin (min m n) → ℝ) :
    let σm : Equiv.Perm (Fin m) :=
      σ.viaFintypeEmbedding (Fin.castLEEmb (Nat.min_le_left m n))
    let σn : Equiv.Perm (Fin n) :=
      σ.viaFintypeEmbedding (Fin.castLEEmb (Nat.min_le_right m n))
    orthogonalRectangularDiagonalProfileMap
        (permutationOrthogonalMatrix σm) (permutationOrthogonalMatrix σn) z =
      rectangularDiagonalProfile (z ∘ σ) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap07.Theorem_7_6.0.rectangularDiagonalProfile_perm_extension_eq")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap07.Theorem_7_6.0.rectangularDiagonalProfile_perm_extension_eq") (σ := σ) (z := z)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap07.Theorem_7_6.0.rectangularDiagonalProfile_perm_extension_eq") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap07.Theorem_7_6.0.rectangularDiagonalProfile_perm_extension_eq") <;> assumption

#print axioms recovered_13
alias «rectangularDiagonalProfile_perm_extension_eq» := recovered_13

private lemma recovered_14
    (x : Fin (min m n) → ℝ) :
    orthogonalRectangularDiagonalProfileMap (rectangularSignOrthogonal (m := m) (n := n) x) 1
        (fun i ↦ |x i|) =
      rectangularDiagonalProfile x := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap07.Theorem_7_6.0.rectangularDiagonalProfile_left_sign_eq")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap07.Theorem_7_6.0.rectangularDiagonalProfile_left_sign_eq") (x := x)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap07.Theorem_7_6.0.rectangularDiagonalProfile_left_sign_eq") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap07.Theorem_7_6.0.rectangularDiagonalProfile_left_sign_eq") <;> assumption

#print axioms recovered_14
alias «rectangularDiagonalProfile_left_sign_eq» := recovered_14

private lemma recovered_15
    (x : Fin (min m n) → ℝ) :
    ∃ U : Matrix.orthogonalGroup (Fin m) ℝ,
      ∃ V : Matrix.orthogonalGroup (Fin n) ℝ,
        rectangularDiagonalProfile x =
          orthogonalRectangularDiagonalProfileMap U V
            (Function.descendingRearrangement (fun i ↦ |x i|)) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap07.Theorem_7_6.0.rectangularDiagonal_eq_orthogonalMap_abs_descending")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap07.Theorem_7_6.0.rectangularDiagonal_eq_orthogonalMap_abs_descending") (x := x)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap07.Theorem_7_6.0.rectangularDiagonal_eq_orthogonalMap_abs_descending") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap07.Theorem_7_6.0.rectangularDiagonal_eq_orthogonalMap_abs_descending") <;> assumption

#print axioms recovered_15
alias «rectangularDiagonalProfile_eq_orthogonalRectangularDiagonalProfileMap_abs_descending» := recovered_15

private lemma recovered_16
    (x : Fin (min m n) → ℝ) (i : Fin (min m n)) :
    0 ≤ Function.descendingRearrangement (fun j ↦ |x j|) i := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap07.Theorem_7_6.0.descendingRearrangement_abs_nonneg")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap07.Theorem_7_6.0.descendingRearrangement_abs_nonneg") (x := x) (i := i)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap07.Theorem_7_6.0.descendingRearrangement_abs_nonneg") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap07.Theorem_7_6.0.descendingRearrangement_abs_nonneg") <;> assumption

#print axioms recovered_16
alias «descendingRearrangement_abs_nonneg» := recovered_16

private lemma recovered_17
    (x : Fin (min m n) → ℝ) :
    singular_value_function (rectangularDiagonalProfile x) =
      Function.descendingRearrangement (fun i ↦ |x i|) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap07.Theorem_7_6.0.singularValue_rectangularDiagonal_eq_abs_descending")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap07.Theorem_7_6.0.singularValue_rectangularDiagonal_eq_abs_descending") (x := x)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap07.Theorem_7_6.0.singularValue_rectangularDiagonal_eq_abs_descending") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap07.Theorem_7_6.0.singularValue_rectangularDiagonal_eq_abs_descending") <;> assumption

#print axioms recovered_17
alias «singular_value_function_rectangularDiagonalProfile_eq_abs_descendingRearrangement» := recovered_17

lemma recovered_18
    (f : (Fin (min m n) → ℝ) → EReal) (hf : IsAbsolutelyPermutationSymmetric f)
    (x : Fin (min m n) → ℝ) :
    (f ∘ singular_value_function) (rectangularDiagonalProfile x) = f x := by
  first
  | exact _root_.absolutely_symmetric_rectangular_diagonal_pullback_eq
  | exact _root_.absolutely_symmetric_rectangular_diagonal_pullback_eq (f := f) (hf := hf) (x := x)
  | solve | apply _root_.absolutely_symmetric_rectangular_diagonal_pullback_eq <;> assumption
  | solve | symm; apply _root_.absolutely_symmetric_rectangular_diagonal_pullback_eq <;> assumption

#print axioms recovered_18
alias «absolutely_symmetric_rectangular_diagonal_pullback_eq» := recovered_18

lemma recovered_19
    (f : (Fin (min m n) → ℝ) → EReal) (hf : IsAbsolutelyPermutationSymmetric f)
    (A : Matrix.orthogonalGroup (Fin (min m n)) ℝ)
    (hA :
      ∀ z : Fin (min m n) → ℝ,
        Function.descendingRearrangement
            (fun i ↦
              |(((A : Matrix (Fin (min m n)) (Fin (min m n)) ℝ)).mulVec z) i|) =
          Function.descendingRearrangement (fun i ↦ |z i|)) :
    (fun z : Fin (min m n) → ℝ ↦
      f (((A : Matrix (Fin (min m n)) (Fin (min m n)) ℝ)).mulVec z)) = f := by
  first
  | exact _root_.precompose_eq_of_preserves_descending
  | exact _root_.precompose_eq_of_preserves_descending (f := f) (hf := hf) (A := A) (hA := hA)
  | solve | apply _root_.precompose_eq_of_preserves_descending <;> assumption
  | solve | symm; apply _root_.precompose_eq_of_preserves_descending <;> assumption

#print axioms recovered_19
alias «absolutely_symmetric_precompose_eq_of_preserves_abs_descendingRearrangement» := recovered_19

private lemma recovered_20
    (f : (Fin (min m n) → ℝ) → EReal) (hf : IsAbsolutelyPermutationSymmetric f)
    (hfconv : is_convex_function f) :
    IsAbsolutelyPermutationSymmetric
      (fun x : Fin (min m n) → ℝ ↦
        conjugate_function f (dotProductEquiv ℝ (Fin (min m n)) x)) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap07.Theorem_7_6.0.dotProduct_conjugate_profile_is_absolutely_permutation_symmetric")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap07.Theorem_7_6.0.dotProduct_conjugate_profile_is_absolutely_permutation_symmetric") (f := f) (hf := hf) (hfconv := hfconv)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap07.Theorem_7_6.0.dotProduct_conjugate_profile_is_absolutely_permutation_symmetric") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap07.Theorem_7_6.0.dotProduct_conjugate_profile_is_absolutely_permutation_symmetric") <;> assumption

#print axioms recovered_20
alias «dotProduct_conjugate_profile_is_absolutely_permutation_symmetric» := recovered_20

private lemma recovered_21
    (f : (Fin (min m n) → ℝ) → EReal) :
    (fun x : Fin (min m n) → ℝ ↦
      conjugate_function
        (fun z : Fin (min m n) → ℝ ↦
          conjugate_function f (dotProductEquiv ℝ (Fin (min m n)) z))
        (dotProductEquiv ℝ (Fin (min m n)) x)) =
      biconjugate_function f := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap07.Theorem_7_6.0.dotProduct_conjugate_profile_biconjugate_eq")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap07.Theorem_7_6.0.dotProduct_conjugate_profile_biconjugate_eq") (f := f)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap07.Theorem_7_6.0.dotProduct_conjugate_profile_biconjugate_eq") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap07.Theorem_7_6.0.dotProduct_conjugate_profile_biconjugate_eq") <;> assumption

#print axioms recovered_21
alias «dotProduct_conjugate_profile_biconjugate_eq» := recovered_21

lemma recovered_22
    (f : (Fin (min m n) → ℝ) → EReal) (hf : IsAbsolutelyPermutationSymmetric f)
    (hf_closed : LowerSemicontinuous f) (hf_convex : is_convex_function f) :
    LowerSemicontinuous (f ∘ singular_value_function) ∧
      is_convex_function (f ∘ singular_value_function) := by
  first
  | exact _root_.absolutely_symmetric_spectral_closed_convex_forward
  | exact _root_.absolutely_symmetric_spectral_closed_convex_forward (f := f) (hf := hf) (hf_closed := hf_closed) (hf_convex := hf_convex)
  | solve | apply _root_.absolutely_symmetric_spectral_closed_convex_forward <;> assumption
  | solve | symm; apply _root_.absolutely_symmetric_spectral_closed_convex_forward <;> assumption

#print axioms recovered_22
alias «absolutely_symmetric_spectral_closed_convex_forward» := recovered_22

lemma recovered_23
    (f : (Fin (min m n) → ℝ) → EReal) (hf : IsAbsolutelyPermutationSymmetric f)
    (hF_closed : LowerSemicontinuous (f ∘ singular_value_function))
    (hF_convex : is_convex_function (f ∘ singular_value_function)) :
    LowerSemicontinuous f ∧ is_convex_function f := by
  first
  | exact _root_.absolutely_symmetric_spectral_closed_convex_reverse
  | exact _root_.absolutely_symmetric_spectral_closed_convex_reverse (f := f) (hf := hf) (hF_closed := hF_closed) (hF_convex := hF_convex)
  | solve | apply _root_.absolutely_symmetric_spectral_closed_convex_reverse <;> assumption
  | solve | symm; apply _root_.absolutely_symmetric_spectral_closed_convex_reverse <;> assumption

#print axioms recovered_23
alias «absolutely_symmetric_spectral_closed_convex_reverse» := recovered_23

theorem recovered_24
    (f : (Fin (min m n) → ℝ) → EReal) (hf : IsAbsolutelyPermutationSymmetric f) :
    (LowerSemicontinuous (f ∘ singular_value_function) ∧
      is_convex_function (f ∘ singular_value_function)) ↔
        (LowerSemicontinuous f ∧ is_convex_function f) := by
  first
  | exact _root_.absolutely_symmetric_spectral_function_closed_convex_iff
  | exact _root_.absolutely_symmetric_spectral_function_closed_convex_iff (f := f) (hf := hf)
  | solve | apply _root_.absolutely_symmetric_spectral_function_closed_convex_iff <;> assumption
  | solve | symm; apply _root_.absolutely_symmetric_spectral_function_closed_convex_iff <;> assumption

#print axioms recovered_24
alias «absolutely_symmetric_spectral_function_closed_convex_iff» := recovered_24
end


end


end Recovery_F_aca94f5ab5c3f0366c85424f
