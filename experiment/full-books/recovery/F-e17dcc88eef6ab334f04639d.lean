import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap07.Proposition_7_5
import FirstOrderMethodsOptimization_Beck_2017.Chap01.Definition_1_18
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Definition_2_6
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Definition_2_7
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Example_2_6
import FirstOrderMethodsOptimization_Beck_2017.Chap04.Definition_4_2
import FirstOrderMethodsOptimization_Beck_2017.Chap04.Theorem_4_1
import FirstOrderMethodsOptimization_Beck_2017.Chap04.Theorem_4_15
import FirstOrderMethodsOptimization_Beck_2017.Chap04.Theorem_4_2
import FirstOrderMethodsOptimization_Beck_2017.Chap06.Theorem_6_24
import FirstOrderMethodsOptimization_Beck_2017.Chap07.Definition_7_15
import FirstOrderMethodsOptimization_Beck_2017.Chap07.Definition_7_8
import FirstOrderMethodsOptimization_Beck_2017.Chap07.Definition_7_9
import FirstOrderMethodsOptimization_Beck_2017.Chap07.Theorem_7_5
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_e17dcc88eef6ab334f04639d

open Lean Elab Term in
elab "recoveryPrivate% " key:str : term => do
  let env ← getEnv
  let requested := key.getString
  let some (name, _) := env.constants.toList.find? (fun (name, _) => name.toString == requested)
    | throwError "Private proof was not found"
  Lean.Meta.mkConstWithFreshMVarLevels name















                                                                               

open InnerProductSpace
open scoped Matrix Matrix.Norms.Frobenius

noncomputable section

section

variable {m n : ℕ}

local notation "𝕄" => Matrix (Fin m) (Fin n) ℝ
local notation "Mₘ" => Matrix (Fin m) (Fin m) ℝ
local notation "Mₙ" => Matrix (Fin n) (Fin n) ℝ
local notation "𝕍" => Fin (min m n) → ℝ

                                                                         

local instance : NormedAddCommGroup 𝕄 := Matrix.frobeniusNormedAddCommGroup

                                                                   

local instance : NormedSpace ℝ 𝕄 := Matrix.frobeniusNormedSpace

                                                                                  

local instance : InnerProductSpace ℝ 𝕄 := Matrix.frobeniusInnerProductSpace

                                                                                               

private abbrev recovered_3 : SeminormedAddCommGroup 𝕍 :=
  (1 : Matrix (Fin (min m n)) (Fin (min m n)) ℝ).toSeminormedAddCommGroup
    Matrix.PosDef.one.posSemidef

                                                                                           

example : @recovered_3 = (by first | exact @(recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap07.Proposition_7_5.0.vectorSeminormedAddCommGroup") | (apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap07.Proposition_7_5.0.vectorSeminormedAddCommGroup") <;> assumption) | (intros; apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap07.Proposition_7_5.0.vectorSeminormedAddCommGroup") <;> assumption)) := rfl
#print axioms recovered_3
private abbrev vectorSeminormedAddCommGroup : SeminormedAddCommGroup 𝕍 :=
  (1 : Matrix (Fin (min m n)) (Fin (min m n)) ℝ).toSeminormedAddCommGroup
    Matrix.PosDef.one.posSemidef

                                                                                           

private abbrev recovered_4 : NormedAddCommGroup 𝕍 :=
  (1 : Matrix (Fin (min m n)) (Fin (min m n)) ℝ).toNormedAddCommGroup Matrix.PosDef.one


example : @recovered_4 = (by first | exact @(recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap07.Proposition_7_5.0.vectorNormedAddCommGroup") | (apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap07.Proposition_7_5.0.vectorNormedAddCommGroup") <;> assumption) | (intros; apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap07.Proposition_7_5.0.vectorNormedAddCommGroup") <;> assumption)) := rfl
#print axioms recovered_4
private abbrev vectorNormedAddCommGroup : NormedAddCommGroup 𝕍 :=
  (1 : Matrix (Fin (min m n)) (Fin (min m n)) ℝ).toNormedAddCommGroup Matrix.PosDef.one


local instance : SeminormedAddCommGroup 𝕍 := vectorSeminormedAddCommGroup

local instance : NormedAddCommGroup 𝕍 := vectorNormedAddCommGroup

local instance : Norm 𝕍 := vectorNormedAddCommGroup.toNorm

local instance : PseudoMetricSpace 𝕍 := vectorNormedAddCommGroup.toPseudoMetricSpace

local instance : MetricSpace 𝕍 := vectorNormedAddCommGroup.toMetricSpace

local instance : UniformSpace 𝕍 := vectorNormedAddCommGroup.toPseudoMetricSpace.toUniformSpace

local instance : TopologicalSpace 𝕍 :=
  vectorNormedAddCommGroup.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace

                                                                                        

local instance : InnerProductSpace ℝ 𝕍 :=
  (1 : Matrix (Fin (min m n)) (Fin (min m n)) ℝ).toInnerProductSpace
    Matrix.PosDef.one.posSemidef

                                                                                        

local instance : LocallyCompactSpace 𝕍 :=
  LocallyCompactSpace.of_finiteDimensional_of_complete ℝ 𝕍

                                                                               

local instance : ProperSpace 𝕍 := ProperSpace.of_locallyCompactSpace ℝ

                                                                                 

local instance : CompleteSpace 𝕍 := complete_of_proper

                                                                           

def recovered_16 (x : Fin (min m n) → ℝ) : Fin (min m n) → ℝ :=
  fun i ↦ if x i < 0 then -1 else 1

                                                                   

example : @recovered_16 = (by first | exact @_root_.signPattern | (apply _root_.signPattern <;> assumption) | (intros; apply _root_.signPattern <;> assumption)) := rfl
#print axioms recovered_16
abbrev signPattern (x : Fin (min m n) → ℝ) : Fin (min m n) → ℝ :=
  fun i ↦ if x i < 0 then -1 else 1

                                                                   

lemma recovered_17 (x : Fin (min m n) → ℝ) (i : Fin (min m n)) :
    |signPattern x i| = 1 := by
  first
  | exact _root_.abs_signPattern
  | exact _root_.abs_signPattern (x := x) (i := i)
  | solve | apply _root_.abs_signPattern <;> assumption
  | solve | symm; apply _root_.abs_signPattern <;> assumption

#print axioms recovered_17
alias «abs_signPattern» := recovered_17

lemma recovered_18 (x : Fin (min m n) → ℝ) (i : Fin (min m n)) :
    signPattern x i * |x i| = x i := by
  first
  | exact _root_.signPattern_mul_abs
  | exact _root_.signPattern_mul_abs (x := x) (i := i)
  | solve | apply _root_.signPattern_mul_abs <;> assumption
  | solve | symm; apply _root_.signPattern_mul_abs <;> assumption

#print axioms recovered_18
alias «signPattern_mul_abs» := recovered_18

noncomputable def recovered_19
    (x : Fin (min m n) → ℝ) : Matrix.orthogonalGroup (Fin (min m n)) ℝ := by
  let s : Fin (min m n) → ℝ := signPattern x
  have hsq : ∀ i : Fin (min m n), s i * s i = 1 := by
    intro i
    by_cases hxi : x i < 0
    · simp [s, signPattern, hxi]
    · simp [s, signPattern, hxi]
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

                                                                 

example : @recovered_19 = (by first | exact @_root_.signDiagonalOrthogonal | (apply _root_.signDiagonalOrthogonal <;> assumption) | (intros; apply _root_.signDiagonalOrthogonal <;> assumption)) := rfl
#print axioms recovered_19
noncomputable abbrev signDiagonalOrthogonal
    (x : Fin (min m n) → ℝ) : Matrix.orthogonalGroup (Fin (min m n)) ℝ := by
  let s : Fin (min m n) → ℝ := signPattern x
  have hsq : ∀ i : Fin (min m n), s i * s i = 1 := by
    intro i
    by_cases hxi : x i < 0
    · simp [s, signPattern, hxi]
    · simp [s, signPattern, hxi]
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

                                                                 

lemma recovered_20
    (x z : Fin (min m n) → ℝ) :
    (((signDiagonalOrthogonal x : Matrix.orthogonalGroup (Fin (min m n)) ℝ) :
        Matrix (Fin (min m n)) (Fin (min m n)) ℝ)).mulVec z =
      fun i ↦ signPattern x i * z i := by
  first
  | exact _root_.signDiagonalOrthogonal_mulVec
  | exact _root_.signDiagonalOrthogonal_mulVec (x := x) (z := z)
  | solve | apply _root_.signDiagonalOrthogonal_mulVec <;> assumption
  | solve | symm; apply _root_.signDiagonalOrthogonal_mulVec <;> assumption

#print axioms recovered_20
alias «signDiagonalOrthogonal_mulVec» := recovered_20

private lemma recovered_21
    (A : Matrix.orthogonalGroup (Fin (min m n)) ℝ)
    (y z : Fin (min m n) → ℝ) :
    dotProduct y
        ((A : Matrix (Fin (min m n)) (Fin (min m n)) ℝ).transpose.mulVec z) =
      dotProduct (A • y) z := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap07.Proposition_7_5.0.dotProduct_transpose_mulVec_eq_dotProduct_smul")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap07.Proposition_7_5.0.dotProduct_transpose_mulVec_eq_dotProduct_smul") (A := A) (y := y) (z := z)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap07.Proposition_7_5.0.dotProduct_transpose_mulVec_eq_dotProduct_smul") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap07.Proposition_7_5.0.dotProduct_transpose_mulVec_eq_dotProduct_smul") <;> assumption

#print axioms recovered_21
alias «dotProduct_transpose_mulVec_eq_dotProduct_smul» := recovered_21

private lemma recovered_22
    (A : Matrix.orthogonalGroup (Fin (min m n)) ℝ)
    (z : Fin (min m n) → ℝ) :
    ((A : Matrix (Fin (min m n)) (Fin (min m n)) ℝ)).mulVec
        ((A : Matrix (Fin (min m n)) (Fin (min m n)) ℝ).transpose.mulVec z) = z := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap07.Proposition_7_5.0.orthogonal_mulVec_transpose_mulVec")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap07.Proposition_7_5.0.orthogonal_mulVec_transpose_mulVec") (A := A) (z := z)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap07.Proposition_7_5.0.orthogonal_mulVec_transpose_mulVec") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap07.Proposition_7_5.0.orthogonal_mulVec_transpose_mulVec") <;> assumption

#print axioms recovered_22
alias «orthogonal_mulVec_transpose_mulVec» := recovered_22

private lemma recovered_23
    (A : Matrix.orthogonalGroup (Fin (min m n)) ℝ) (x : Fin (min m n) → ℝ) :
    ((A : Matrix (Fin (min m n)) (Fin (min m n)) ℝ).transpose).mulVec
        ((A : Matrix (Fin (min m n)) (Fin (min m n)) ℝ).mulVec x) = x := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap07.Proposition_7_5.0.proposition7_5_orthogonal_transpose_mulVec_mulVec")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap07.Proposition_7_5.0.proposition7_5_orthogonal_transpose_mulVec_mulVec") (A := A) (x := x)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap07.Proposition_7_5.0.proposition7_5_orthogonal_transpose_mulVec_mulVec") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap07.Proposition_7_5.0.proposition7_5_orthogonal_transpose_mulVec_mulVec") <;> assumption

#print axioms recovered_23
alias «proposition7_5_orthogonal_transpose_mulVec_mulVec» := recovered_23

private lemma recovered_24
    (A : Matrix.orthogonalGroup (Fin (min m n)) ℝ)
    (f : (Fin (min m n) → ℝ) → EReal)
    (y : Fin (min m n) → ℝ) :
    Set.range
        (fun x : Fin (min m n) → ℝ ↦
          (((dotProductEquiv ℝ (Fin (min m n)) y) x : ℝ) : EReal) - f (A • x)) =
      Set.range
        (fun z : Fin (min m n) → ℝ ↦
          (((dotProductEquiv ℝ (Fin (min m n)) (A • y)) z : ℝ) : EReal) - f z) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap07.Proposition_7_5.0.conjugate_integrand_range_precompose_orthogonal_eq")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap07.Proposition_7_5.0.conjugate_integrand_range_precompose_orthogonal_eq") (A := A) (f := f) (y := y)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap07.Proposition_7_5.0.conjugate_integrand_range_precompose_orthogonal_eq") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap07.Proposition_7_5.0.conjugate_integrand_range_precompose_orthogonal_eq") <;> assumption

#print axioms recovered_24
alias «conjugate_integrand_range_precompose_orthogonal_eq» := recovered_24

private lemma recovered_25
    (A : Matrix.orthogonalGroup (Fin (min m n)) ℝ)
    (f : (Fin (min m n) → ℝ) → EReal)
    (y : Fin (min m n) → ℝ) :
    conjugate_function (fun x : Fin (min m n) → ℝ ↦ f (A • x))
        (dotProductEquiv ℝ (Fin (min m n)) y) =
      conjugate_function f (dotProductEquiv ℝ (Fin (min m n)) (A • y)) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap07.Proposition_7_5.0.conjugate_function_precompose_orthogonal_eq")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap07.Proposition_7_5.0.conjugate_function_precompose_orthogonal_eq") (A := A) (f := f) (y := y)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap07.Proposition_7_5.0.conjugate_function_precompose_orthogonal_eq") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap07.Proposition_7_5.0.conjugate_function_precompose_orthogonal_eq") <;> assumption

#print axioms recovered_25
alias «conjugate_function_precompose_orthogonal_eq» := recovered_25

def recovered_26
    (x : Fin (min m n) → ℝ) : Fin m → ℝ :=
  fun i ↦
    if h : i.1 < min m n then
      signPattern x ⟨i.1, h⟩
    else 1

                                                                                

example : @recovered_26 = (by first | exact @_root_.rectangularSignPattern | (apply _root_.rectangularSignPattern <;> assumption) | (intros; apply _root_.rectangularSignPattern <;> assumption)) := rfl
#print axioms recovered_26
abbrev rectangularSignPattern
    (x : Fin (min m n) → ℝ) : Fin m → ℝ :=
  fun i ↦
    if h : i.1 < min m n then
      signPattern x ⟨i.1, h⟩
    else 1

                                                                                

noncomputable def recovered_27
    (x : Fin (min m n) → ℝ) : Matrix.orthogonalGroup (Fin m) ℝ := by
  let s : Fin m → ℝ := rectangularSignPattern (m := m) (n := n) x
  have hsq : ∀ i : Fin m, s i * s i = 1 := by
    intro i
    by_cases hi : i.1 < min m n
    · have hcoord : signPattern x ⟨i.1, hi⟩ * signPattern x ⟨i.1, hi⟩ = 1 := by
                                                                    
        by_cases hneg : x ⟨i.1, hi⟩ < 0
        · simp [signPattern, hneg]
        · simp [signPattern, hneg]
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

                                                                                             
                                                                                       

example : @recovered_27 = (by first | exact @_root_.rectangularSignOrthogonal | (apply _root_.rectangularSignOrthogonal <;> assumption) | (intros; apply _root_.rectangularSignOrthogonal <;> assumption)) := rfl
#print axioms recovered_27
noncomputable abbrev rectangularSignOrthogonal
    (x : Fin (min m n) → ℝ) : Matrix.orthogonalGroup (Fin m) ℝ := by
  let s : Fin m → ℝ := rectangularSignPattern (m := m) (n := n) x
  have hsq : ∀ i : Fin m, s i * s i = 1 := by
    intro i
    by_cases hi : i.1 < min m n
    · have hcoord : signPattern x ⟨i.1, hi⟩ * signPattern x ⟨i.1, hi⟩ = 1 := by
                                                                    
        by_cases hneg : x ⟨i.1, hi⟩ < 0
        · simp [signPattern, hneg]
        · simp [signPattern, hneg]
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

                                                                                             
                                                                                       

lemma recovered_28
    (σ : Equiv.Perm (Fin (min m n))) (z : Fin (min m n) → ℝ) (i : Fin m) (j : Fin n) :
    let σm : Equiv.Perm (Fin m) :=
      σ.viaFintypeEmbedding (Fin.castLEEmb (Nat.min_le_left m n))
    let σn : Equiv.Perm (Fin n) :=
      σ.viaFintypeEmbedding (Fin.castLEEmb (Nat.min_le_right m n))
    (orthogonalRectangularDiagonalProfileMap
        (permutationOrthogonalMatrix σm) (permutationOrthogonalMatrix σn) z) i j =
      if h : i.1 = j.1 then z (σ ⟨i.1, Nat.lt_min.mpr ⟨i.2, h ▸ j.2⟩⟩) else 0 := by
  first
  | exact _root_.rectangularDiagonalProfile_perm_extension_apply
  | exact _root_.rectangularDiagonalProfile_perm_extension_apply (σ := σ) (z := z) (i := i) (j := j)
  | solve | apply _root_.rectangularDiagonalProfile_perm_extension_apply <;> assumption
  | solve | symm; apply _root_.rectangularDiagonalProfile_perm_extension_apply <;> assumption

#print axioms recovered_28
alias «rectangularDiagonalProfile_perm_extension_apply» := recovered_28

lemma recovered_29
    (σ : Equiv.Perm (Fin (min m n))) (z : Fin (min m n) → ℝ) :
    let σm : Equiv.Perm (Fin m) :=
      σ.viaFintypeEmbedding (Fin.castLEEmb (Nat.min_le_left m n))
    let σn : Equiv.Perm (Fin n) :=
      σ.viaFintypeEmbedding (Fin.castLEEmb (Nat.min_le_right m n))
    orthogonalRectangularDiagonalProfileMap
        (permutationOrthogonalMatrix σm) (permutationOrthogonalMatrix σn) z =
      rectangularDiagonalProfile (z ∘ σ) := by
  first
  | exact _root_.rectangularDiagonalProfile_perm_extension_eq
  | exact _root_.rectangularDiagonalProfile_perm_extension_eq (σ := σ) (z := z)
  | solve | apply _root_.rectangularDiagonalProfile_perm_extension_eq <;> assumption
  | solve | symm; apply _root_.rectangularDiagonalProfile_perm_extension_eq <;> assumption

#print axioms recovered_29
alias «rectangularDiagonalProfile_perm_extension_eq» := recovered_29

lemma recovered_30
    (x : Fin (min m n) → ℝ) :
    orthogonalRectangularDiagonalProfileMap (rectangularSignOrthogonal (m := m) (n := n) x) 1
        (fun i ↦ |x i|) =
      rectangularDiagonalProfile x := by
  first
  | exact _root_.rectangularDiagonalProfile_left_sign_eq
  | exact _root_.rectangularDiagonalProfile_left_sign_eq (x := x)
  | solve | apply _root_.rectangularDiagonalProfile_left_sign_eq <;> assumption
  | solve | symm; apply _root_.rectangularDiagonalProfile_left_sign_eq <;> assumption

#print axioms recovered_30
alias «rectangularDiagonalProfile_left_sign_eq» := recovered_30

lemma recovered_31
    (x : Fin (min m n) → ℝ) :
    ∃ U : Matrix.orthogonalGroup (Fin m) ℝ,
      ∃ V : Matrix.orthogonalGroup (Fin n) ℝ,
        rectangularDiagonalProfile x =
          orthogonalRectangularDiagonalProfileMap U V
            (Function.descendingRearrangement (fun i ↦ |x i|)) := by
  first
  | exact _root_.rectangularDiagonalProfile_eq_orthogonal_abs_descending
  | exact _root_.rectangularDiagonalProfile_eq_orthogonal_abs_descending (x := x)
  | solve | apply _root_.rectangularDiagonalProfile_eq_orthogonal_abs_descending <;> assumption
  | solve | symm; apply _root_.rectangularDiagonalProfile_eq_orthogonal_abs_descending <;> assumption

#print axioms recovered_31
alias «rectangularDiagonalProfile_eq_orthogonalRectangularDiagonalProfileMap_abs_descending» := recovered_31

lemma recovered_32
    (x : Fin (min m n) → ℝ) (i : Fin (min m n)) :
    0 ≤ Function.descendingRearrangement (fun j ↦ |x j|) i := by
  first
  | exact _root_.descendingRearrangement_abs_nonneg
  | exact _root_.descendingRearrangement_abs_nonneg (x := x) (i := i)
  | solve | apply _root_.descendingRearrangement_abs_nonneg <;> assumption
  | solve | symm; apply _root_.descendingRearrangement_abs_nonneg <;> assumption

#print axioms recovered_32
alias «descendingRearrangement_abs_nonneg» := recovered_32

lemma recovered_33
    (x : Fin (min m n) → ℝ) :
    singular_value_function (rectangularDiagonalProfile x) =
      Function.descendingRearrangement (fun i ↦ |x i|) := by
  first
  | exact _root_.singular_value_function_rectangularDiagonalProfile_eq_abs_descending
  | exact _root_.singular_value_function_rectangularDiagonalProfile_eq_abs_descending (x := x)
  | solve | apply _root_.singular_value_function_rectangularDiagonalProfile_eq_abs_descending <;> assumption
  | solve | symm; apply _root_.singular_value_function_rectangularDiagonalProfile_eq_abs_descending <;> assumption

#print axioms recovered_33
alias «singular_value_function_rectangularDiagonalProfile_eq_abs_descendingRearrangement» := recovered_33

lemma recovered_34
    (f : (Fin (min m n) → ℝ) → EReal) (hf : Function.IsAbsolutelyPermutationSymmetric f)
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
  | exact _root_.absolutelySymmetric_precompose_eq_of_abs_descending
  | exact _root_.absolutelySymmetric_precompose_eq_of_abs_descending (f := f) (hf := hf) (A := A) (hA := hA)
  | solve | apply _root_.absolutelySymmetric_precompose_eq_of_abs_descending <;> assumption
  | solve | symm; apply _root_.absolutelySymmetric_precompose_eq_of_abs_descending <;> assumption

#print axioms recovered_34
alias «absolutelySymmetric_precompose_eq_of_preserves_abs_descendingRearrangement» := recovered_34

lemma recovered_35
    (f : (Fin (min m n) → ℝ) → EReal) (hf : Function.IsAbsolutelyPermutationSymmetric f)
    (hfconv : is_convex_function f) :
    Function.IsAbsolutelyPermutationSymmetric
      (fun x : Fin (min m n) → ℝ ↦
        conjugate_function f (dotProductEquiv ℝ (Fin (min m n)) x)) := by
  first
  | exact _root_.dotProduct_conjugate_profile_is_absolutely_permutation_symmetric
  | exact _root_.dotProduct_conjugate_profile_is_absolutely_permutation_symmetric (f := f) (hf := hf) (hfconv := hfconv)
  | solve | apply _root_.dotProduct_conjugate_profile_is_absolutely_permutation_symmetric <;> assumption
  | solve | symm; apply _root_.dotProduct_conjugate_profile_is_absolutely_permutation_symmetric <;> assumption

#print axioms recovered_35
alias «dotProduct_conjugate_profile_is_absolutely_permutation_symmetric» := recovered_35

private lemma recovered_36
    (f : (Fin (min m n) → ℝ) → EReal) :
    (fun x : Fin (min m n) → ℝ ↦
      conjugate_function
        (fun z : Fin (min m n) → ℝ ↦
          conjugate_function f (dotProductEquiv ℝ (Fin (min m n)) z))
        (dotProductEquiv ℝ (Fin (min m n)) x)) =
      biconjugate_function f := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap07.Proposition_7_5.0.dotProduct_conjugate_profile_biconjugate_eq")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap07.Proposition_7_5.0.dotProduct_conjugate_profile_biconjugate_eq") (f := f)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap07.Proposition_7_5.0.dotProduct_conjugate_profile_biconjugate_eq") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap07.Proposition_7_5.0.dotProduct_conjugate_profile_biconjugate_eq") <;> assumption

#print axioms recovered_36
alias «dotProduct_conjugate_profile_biconjugate_eq» := recovered_36

def recovered_37 (x : Fin (min m n) → ℝ) : 𝕄 :=
  fun i j ↦
    if h : i.1 = j.1 then
      x ⟨i.1, Nat.lt_min.mpr ⟨i.2, h ▸ j.2⟩⟩
    else 0

                                                                                                
                                                                   
                                                                                             
                                        

example : @recovered_37 = (by first | exact @_root_.rectangularDiagonal | (apply _root_.rectangularDiagonal <;> assumption) | (intros; apply _root_.rectangularDiagonal <;> assumption)) := rfl
#print axioms recovered_37
abbrev rectangularDiagonal (x : Fin (min m n) → ℝ) : 𝕄 :=
  fun i j ↦
    if h : i.1 = j.1 then
      x ⟨i.1, Nat.lt_min.mpr ⟨i.2, h ▸ j.2⟩⟩
    else 0

                                                                                                
                                                                   
                                                                                             
                                        

theorem recovered_38 (x : Fin (min m n) → ℝ) (i : Fin m) (j : Fin n) :
    rectangularDiagonal x i j =
      if h : i.1 = j.1 then
        x ⟨i.1, Nat.lt_min.mpr ⟨i.2, h ▸ j.2⟩⟩
      else 0 := by
  first
  | exact _root_.rectangularDiagonal_apply
  | exact _root_.rectangularDiagonal_apply (x := x) (i := i) (j := j)
  | solve | apply _root_.rectangularDiagonal_apply <;> assumption
  | solve | symm; apply _root_.rectangularDiagonal_apply <;> assumption

#print axioms recovered_38
alias «rectangularDiagonal_apply» := recovered_38

def recovered_39
    (U : Matrix.orthogonalGroup (Fin m) ℝ) (V : Matrix.orthogonalGroup (Fin n) ℝ) :
    (Fin (min m n) → ℝ) → 𝕄 :=
  fun x ↦
    (U : Matrix (Fin m) (Fin m) ℝ) * rectangularDiagonal x *
      ((V : Matrix (Fin n) (Fin n) ℝ)ᵀ)

                                                                                               
                                                
                                                                   
                                    

example : @recovered_39 = (by first | exact @_root_.orthogonalRectangularDiagonalMap | (apply _root_.orthogonalRectangularDiagonalMap <;> assumption) | (intros; apply _root_.orthogonalRectangularDiagonalMap <;> assumption)) := rfl
#print axioms recovered_39
abbrev orthogonalRectangularDiagonalMap
    (U : Matrix.orthogonalGroup (Fin m) ℝ) (V : Matrix.orthogonalGroup (Fin n) ℝ) :
    (Fin (min m n) → ℝ) → 𝕄 :=
  fun x ↦
    (U : Matrix (Fin m) (Fin m) ℝ) * rectangularDiagonal x *
      ((V : Matrix (Fin n) (Fin n) ℝ)ᵀ)

                                                                                               
                                                
                                                                   
                                    

@[simp] theorem recovered_40
    (U : Matrix.orthogonalGroup (Fin m) ℝ) (V : Matrix.orthogonalGroup (Fin n) ℝ)
    (x : Fin (min m n) → ℝ) :
    orthogonalRectangularDiagonalMap U V x =
      (U : Matrix (Fin m) (Fin m) ℝ) * rectangularDiagonal x *
        ((V : Matrix (Fin n) (Fin n) ℝ)ᵀ) := by
  first
  | exact _root_.orthogonalRectangularDiagonalMap_apply
  | exact _root_.orthogonalRectangularDiagonalMap_apply (U := U) (V := V) (x := x)
  | solve | apply _root_.orthogonalRectangularDiagonalMap_apply <;> assumption
  | solve | symm; apply _root_.orthogonalRectangularDiagonalMap_apply <;> assumption

#print axioms recovered_40
alias «orthogonalRectangularDiagonalMap_apply» := recovered_40

def recovered_41 (C : Set (Fin (min m n) → ℝ)) : Set 𝕄 :=
  singular_value_function ⁻¹' C

                                                                                           

example : @recovered_41 = (by first | exact @_root_.rectangularSpectralSet | (apply _root_.rectangularSpectralSet <;> assumption) | (intros; apply _root_.rectangularSpectralSet <;> assumption)) := rfl
#print axioms recovered_41
abbrev rectangularSpectralSet (C : Set (Fin (min m n) → ℝ)) : Set 𝕄 :=
  singular_value_function ⁻¹' C

                                                                                           

theorem recovered_42 (C : Set (Fin (min m n) → ℝ)) :
    rectangularSpectralSet C = singular_value_function ⁻¹' C := by
  first
  | exact _root_.rectangularSpectralSet_eq_preimage
  | exact _root_.rectangularSpectralSet_eq_preimage (C := C)
  | solve | apply _root_.rectangularSpectralSet_eq_preimage <;> assumption
  | solve | symm; apply _root_.rectangularSpectralSet_eq_preimage <;> assumption

#print axioms recovered_42
alias «rectangularSpectralSet_eq_preimage» := recovered_42

theorem recovered_43 {C : Set (Fin (min m n) → ℝ)} {Y : 𝕄} :
    Y ∈ rectangularSpectralSet C ↔ singular_value_function Y ∈ C := by
  first
  | exact _root_.mem_rectangularSpectralSet_iff
  | exact _root_.mem_rectangularSpectralSet_iff (C := C) (Y := Y)
  | solve | apply _root_.mem_rectangularSpectralSet_iff <;> assumption
  | solve | symm; apply _root_.mem_rectangularSpectralSet_iff <;> assumption

#print axioms recovered_43
alias «mem_rectangularSpectralSet_iff» := recovered_43

lemma recovered_44 (x : Fin (min m n) → ℝ) :
    rectangularDiagonal x = rectangularDiagonalProfile x := by
  first
  | exact _root_.rectangularDiagonal_eq_profile
  | exact _root_.rectangularDiagonal_eq_profile (x := x)
  | solve | apply _root_.rectangularDiagonal_eq_profile <;> assumption
  | solve | symm; apply _root_.rectangularDiagonal_eq_profile <;> assumption

#print axioms recovered_44
alias «rectangularDiagonal_eq_profile» := recovered_44

lemma recovered_45
    (U : Matrix.orthogonalGroup (Fin m) ℝ) (V : Matrix.orthogonalGroup (Fin n) ℝ)
    (x : Fin (min m n) → ℝ) :
    orthogonalRectangularDiagonalMap U V x =
      orthogonalRectangularDiagonalProfileMap U V x := by
  first
  | exact _root_.orthogonalRectangularDiagonalMap_eq_profileMap
  | exact _root_.orthogonalRectangularDiagonalMap_eq_profileMap (U := U) (V := V) (x := x)
  | solve | apply _root_.orthogonalRectangularDiagonalMap_eq_profileMap <;> assumption
  | solve | symm; apply _root_.orthogonalRectangularDiagonalMap_eq_profileMap <;> assumption

#print axioms recovered_45
alias «orthogonalRectangularDiagonalMap_eq_profileMap» := recovered_45

lemma recovered_46
    (C : Set (Fin (min m n) → ℝ))
    (hC_abs : Function.IsAbsolutelyPermutationSymmetric (extendedIndicator C))
    {z : Fin (min m n) → ℝ} (hz : z ∈ C) :
    Function.descendingRearrangement (fun i ↦ |z i|) ∈ C := by
  first
  | exact _root_.descendingAbs_mem_of_mem
  | exact _root_.descendingAbs_mem_of_mem (C := C) (hC_abs := hC_abs) (z := z) (hz := hz)
  | solve | apply _root_.descendingAbs_mem_of_mem <;> assumption
  | solve | symm; apply _root_.descendingAbs_mem_of_mem <;> assumption

#print axioms recovered_46
alias «descendingAbs_mem_of_mem» := recovered_46

lemma recovered_47
    (f : (Fin (min m n) → ℝ) → EReal)
    (hf : Function.IsAbsolutelyPermutationSymmetric f)
    (hf_closed : LowerSemicontinuous f) (hf_convex : is_convex_function f) :
    LowerSemicontinuous (f ∘ singular_value_function) ∧
      is_convex_function (f ∘ singular_value_function) := by
  first
  | exact _root_.absolutelySymmetricSpectralClosedConvexForward
  | exact _root_.absolutelySymmetricSpectralClosedConvexForward (f := f) (hf := hf) (hf_closed := hf_closed) (hf_convex := hf_convex)
  | solve | apply _root_.absolutelySymmetricSpectralClosedConvexForward <;> assumption
  | solve | symm; apply _root_.absolutelySymmetricSpectralClosedConvexForward <;> assumption

#print axioms recovered_47
alias «absolutelySymmetricSpectralClosedConvexForward» := recovered_47

lemma recovered_48
    (C : Set (Fin (min m n) → ℝ))
    (hC_abs : Function.IsAbsolutelyPermutationSymmetric (extendedIndicator C))
    (hC_closed : IsClosed C) (hC_convex : Convex ℝ C) :
    Convex ℝ (rectangularSpectralSet C) := by
  first
  | exact _root_.convex_rectangularSpectralSet_of_absSymm_closed_convex
  | exact _root_.convex_rectangularSpectralSet_of_absSymm_closed_convex (C := C) (hC_abs := hC_abs) (hC_closed := hC_closed) (hC_convex := hC_convex)
  | solve | apply _root_.convex_rectangularSpectralSet_of_absSymm_closed_convex <;> assumption
  | solve | symm; apply _root_.convex_rectangularSpectralSet_of_absSymm_closed_convex <;> assumption

#print axioms recovered_48
alias «convex_rectangularSpectralSet_of_absSymm_closed_convex» := recovered_48

lemma recovered_49
    (U U1 : Matrix.orthogonalGroup (Fin m) ℝ)
    (V V1 : Matrix.orthogonalGroup (Fin n) ℝ)
    (x : Fin (min m n) → ℝ) :
    ((U : Mₘ)ᵀ) * orthogonalRectangularDiagonalMap U1 V1 x * (V : Mₙ) =
      orthogonalRectangularDiagonalMap (U⁻¹ * U1) (V⁻¹ * V1) x := by
  first
  | exact _root_.orthogonal_transport_orthogonalRectangularDiagonalMap_eq
  | exact _root_.orthogonal_transport_orthogonalRectangularDiagonalMap_eq (U := U) (U1 := U1) (V := V) (V1 := V1) (x := x)
  | solve | apply _root_.orthogonal_transport_orthogonalRectangularDiagonalMap_eq <;> assumption
  | solve | symm; apply _root_.orthogonal_transport_orthogonalRectangularDiagonalMap_eq <;> assumption

#print axioms recovered_49
alias «orthogonal_transport_orthogonalRectangularDiagonalMap_eq» := recovered_49

lemma recovered_50
    (U : Matrix.orthogonalGroup (Fin m) ℝ) (V : Matrix.orthogonalGroup (Fin n) ℝ)
    (x : Fin (min m n) → ℝ) :
    ((U : Mₘ)ᵀ) * orthogonalRectangularDiagonalMap U V x * (V : Mₙ) =
      rectangularDiagonal x := by
  first
  | exact _root_.orthogonalRectangularDiagonalMap_conjugate_eq
  | exact _root_.orthogonalRectangularDiagonalMap_conjugate_eq (U := U) (V := V) (x := x)
  | solve | apply _root_.orthogonalRectangularDiagonalMap_conjugate_eq <;> assumption
  | solve | symm; apply _root_.orthogonalRectangularDiagonalMap_conjugate_eq <;> assumption

#print axioms recovered_50
alias «orthogonal_conjugate_orthogonalRectangularDiagonalMap_eq_rectangularDiagonal» := recovered_50

lemma recovered_51
    (U : Matrix.orthogonalGroup (Fin m) ℝ) (V : Matrix.orthogonalGroup (Fin n) ℝ)
    (Z : 𝕄) :
    singular_value_function (((U : Mₘ)ᵀ) * Z * (V : Mₙ)) = singular_value_function Z := by
  first
  | exact _root_.singular_value_function_orthogonal_rectangular_eq
  | exact _root_.singular_value_function_orthogonal_rectangular_eq (U := U) (V := V) (Z := Z)
  | solve | apply _root_.singular_value_function_orthogonal_rectangular_eq <;> assumption
  | solve | symm; apply _root_.singular_value_function_orthogonal_rectangular_eq <;> assumption

#print axioms recovered_51
alias «singular_value_function_orthogonal_rectangular_eq» := recovered_51

lemma recovered_52
    (U : Matrix.orthogonalGroup (Fin m) ℝ) (V : Matrix.orthogonalGroup (Fin n) ℝ)
    (z : Fin (min m n) → ℝ) :
    singular_value_function (orthogonalRectangularDiagonalMap U V z) =
      Function.descendingRearrangement (fun i ↦ |z i|) := by
  first
  | exact _root_.singularValueFunction_orthogonalRectangularDiagonalMap_eq_absDescending
  | exact _root_.singularValueFunction_orthogonalRectangularDiagonalMap_eq_absDescending (U := U) (V := V) (z := z)
  | solve | apply _root_.singularValueFunction_orthogonalRectangularDiagonalMap_eq_absDescending <;> assumption
  | solve | symm; apply _root_.singularValueFunction_orthogonalRectangularDiagonalMap_eq_absDescending <;> assumption

#print axioms recovered_52
alias «singularValueFunction_orthogonalRectangularDiagonalMap_eq_absDescending» := recovered_52

lemma recovered_53
    (U : Matrix.orthogonalGroup (Fin m) ℝ) (V : Matrix.orthogonalGroup (Fin n) ℝ)
    (A : 𝕄) :
    ‖((U : Mₘ)ᵀ) * A * (V : Mₙ)‖ = ‖A‖ := by
  first
  | exact _root_.frobenius_norm_orthogonal_rectangular_eq
  | exact _root_.frobenius_norm_orthogonal_rectangular_eq (U := U) (V := V) (A := A)
  | solve | apply _root_.frobenius_norm_orthogonal_rectangular_eq <;> assumption
  | solve | symm; apply _root_.frobenius_norm_orthogonal_rectangular_eq <;> assumption

#print axioms recovered_53
alias «frobenius_norm_orthogonal_rectangular_eq» := recovered_53

lemma recovered_54 (x : Fin (min m n) → ℝ) :
    Matrix.trace ((rectangularDiagonal x)ᵀ * rectangularDiagonal x) = ∑ i, x i ^ 2 := by
  first
  | exact _root_.rectangularDiagonal_trace_sum_sq
  | exact _root_.rectangularDiagonal_trace_sum_sq (x := x)
  | solve | apply _root_.rectangularDiagonal_trace_sum_sq <;> assumption
  | solve | symm; apply _root_.rectangularDiagonal_trace_sum_sq <;> assumption

#print axioms recovered_54
alias «rectangularDiagonal_trace_sum_sq» := recovered_54

lemma recovered_55
    (x : Fin (min m n) → ℝ) :
    ‖rectangularDiagonal x‖ = ‖x‖ := by
  first
  | exact _root_.frobenius_norm_rectangularDiagonal_eq
  | exact _root_.frobenius_norm_rectangularDiagonal_eq (x := x)
  | solve | apply _root_.frobenius_norm_rectangularDiagonal_eq <;> assumption
  | solve | symm; apply _root_.frobenius_norm_rectangularDiagonal_eq <;> assumption

#print axioms recovered_55
alias «frobenius_norm_rectangularDiagonal_eq» := recovered_55

lemma recovered_56
    (x y : Fin (min m n) → ℝ) :
    ‖rectangularDiagonal x - rectangularDiagonal y‖ = ‖x - y‖ := by
  first
  | exact _root_.frobenius_norm_rectangularDiagonal_sub_eq
  | exact _root_.frobenius_norm_rectangularDiagonal_sub_eq (x := x) (y := y)
  | solve | apply _root_.frobenius_norm_rectangularDiagonal_sub_eq <;> assumption
  | solve | symm; apply _root_.frobenius_norm_rectangularDiagonal_sub_eq <;> assumption

#print axioms recovered_56
alias «frobenius_norm_rectangularDiagonal_sub_eq» := recovered_56

lemma recovered_57
    (U : Matrix.orthogonalGroup (Fin m) ℝ) (V : Matrix.orthogonalGroup (Fin n) ℝ)
    (x y : Fin (min m n) → ℝ) :
    ‖orthogonalRectangularDiagonalMap U V x - orthogonalRectangularDiagonalMap U V y‖ =
      ‖x - y‖ := by
  first
  | exact _root_.orthogonalRectangularDiagonal_distance_eq
  | exact _root_.orthogonalRectangularDiagonal_distance_eq (U := U) (V := V) (x := x) (y := y)
  | solve | apply _root_.orthogonalRectangularDiagonal_distance_eq <;> assumption
  | solve | symm; apply _root_.orthogonalRectangularDiagonal_distance_eq <;> assumption

#print axioms recovered_57
alias «orthogonalRectangularDiagonal_distance_eq» := recovered_57

lemma recovered_58
    (W X : 𝕄) :
    ‖singular_value_function W - singular_value_function X‖ ≤ ‖W - X‖ := by
  first
  | exact _root_.singularValueDistance_le_frobeniusDistance
  | exact _root_.singularValueDistance_le_frobeniusDistance (W := W) (X := X)
  | solve | apply _root_.singularValueDistance_le_frobeniusDistance <;> assumption
  | solve | symm; apply _root_.singularValueDistance_le_frobeniusDistance <;> assumption

#print axioms recovered_58
alias «singularValueDistance_le_frobeniusDistance» := recovered_58

theorem recovered_59
    (C : Set (Fin (min m n) → ℝ))
    (hC_abs : Function.IsAbsolutelyPermutationSymmetric (extendedIndicator C))
    (hC_nonempty : C.Nonempty) (hC_closed : IsClosed C) (hC_convex : Convex ℝ C)
    (X : 𝕄) (U : Matrix.orthogonalGroup (Fin m) ℝ) (V : Matrix.orthogonalGroup (Fin n) ℝ)
    (hsvd : X = orthogonalRectangularDiagonalMap U V (singular_value_function X)) :
    P[rectangularSpectralSet C] X =
      orthogonalRectangularDiagonalMap U V '' P[C] (singular_value_function X) := by
  first
  | exact _root_.projection_rectangularSpectralSet_eq_image_projection_singular_values
  | exact _root_.projection_rectangularSpectralSet_eq_image_projection_singular_values (C := C) (hC_abs := hC_abs) (hC_nonempty := hC_nonempty) (hC_closed := hC_closed) (hC_convex := hC_convex) (X := X) (U := U) (V := V) (hsvd := hsvd)
  | solve | apply _root_.projection_rectangularSpectralSet_eq_image_projection_singular_values <;> assumption
  | solve | symm; apply _root_.projection_rectangularSpectralSet_eq_image_projection_singular_values <;> assumption

#print axioms recovered_59
alias «projection_mapping_rectangularSpectralSet_eq_image_projection_mapping_singular_values» := recovered_59
end


end


end Recovery_F_e17dcc88eef6ab334f04639d
