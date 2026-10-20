import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap07.Theorem_7_3
import FirstOrderMethodsOptimization_Beck_2017.Chap01.Definition_1_33
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Definition_2_6
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Definition_2_7
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Theorem_2_6
import FirstOrderMethodsOptimization_Beck_2017.Chap04.Theorem_4_1
import FirstOrderMethodsOptimization_Beck_2017.Chap04.Theorem_4_15
import FirstOrderMethodsOptimization_Beck_2017.Chap04.Theorem_4_2
import FirstOrderMethodsOptimization_Beck_2017.Chap06.Definition_6_1
import FirstOrderMethodsOptimization_Beck_2017.Chap06.Theorem_6_3
import FirstOrderMethodsOptimization_Beck_2017.Chap07.Definition_7_8
import FirstOrderMethodsOptimization_Beck_2017.Chap07.Theorem_7_2
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_08bad0aac363ff673ab2dc47

open Lean Elab Term in
elab "recoveryPrivate% " key:str : term => do
  let env ← getEnv
  let requested := key.getString
  let some (name, _) := env.constants.toList.find? (fun (name, _) => name.toString == requested)
    | throwError "Private proof was not found"
  Lean.Meta.mkConstWithFreshMVarLevels name














                                                                               

open Matrix
open scoped Matrix Matrix.Norms.Frobenius

noncomputable section

section

variable {n : ℕ}

local notation "Mₙ" => Matrix (Fin n) (Fin n) ℝ
local notation "𝕊" => symmetricMatrices n
local notation "symmetricEigenvalues" => symmetric_eigenvalue_function

                                                                         

local instance recovered_0 : NormedAddCommGroup Mₙ :=
  Matrix.frobeniusNormedAddCommGroup

example : @recovered_0 = (by first | exact @_root_.theorem7_3_frobeniusNormedAddCommGroup | (apply _root_.theorem7_3_frobeniusNormedAddCommGroup <;> assumption) | (intros; apply _root_.theorem7_3_frobeniusNormedAddCommGroup <;> assumption)) := rfl
#print axioms recovered_0

local instance recovered_1 : NormedSpace ℝ Mₙ :=
  Matrix.frobeniusNormedSpace

example : @recovered_1 = (by first | exact @_root_.theorem7_3_frobeniusNormedSpace | (apply _root_.theorem7_3_frobeniusNormedSpace <;> assumption) | (intros; apply _root_.theorem7_3_frobeniusNormedSpace <;> assumption)) := rfl
#print axioms recovered_1

local instance recovered_2 : InnerProductSpace ℝ Mₙ :=
  Matrix.frobeniusInnerProductSpace

                                            
                                                                                              
                       

example : @recovered_2 = (by first | exact @_root_.theorem7_3_frobeniusInnerProductSpace | (apply _root_.theorem7_3_frobeniusInnerProductSpace <;> assumption) | (intros; apply _root_.theorem7_3_frobeniusInnerProductSpace <;> assumption)) := rfl
#print axioms recovered_2

theorem Matrix.IsSymm.recovered_3 {X : Mₙ} (hX : X.IsSymm) :
    X.IsHermitian := by
  first
  | exact _root_.Matrix.IsSymm.theorem7_3_isHermitian_of_real
  | exact _root_.Matrix.IsSymm.theorem7_3_isHermitian_of_real (X := X) (hX := hX)
  | solve | apply _root_.Matrix.IsSymm.theorem7_3_isHermitian_of_real <;> assumption
  | solve | symm; apply _root_.Matrix.IsSymm.theorem7_3_isHermitian_of_real <;> assumption

#print axioms Matrix.IsSymm.recovered_3

noncomputable def recovered_4 (X : Mₙ) (hX : X.IsSymm) : Fin n → ℝ :=
  hX.theorem7_3_isHermitian_of_real.eigenvalues

                                                                                             
                                                                   
                                                                                            
                                          

example : @recovered_4 = (by first | exact @_root_.symmetricMatrixEigenvalues | (apply _root_.symmetricMatrixEigenvalues <;> assumption) | (intros; apply _root_.symmetricMatrixEigenvalues <;> assumption)) := rfl
#print axioms recovered_4

@[simp] theorem recovered_5 (X : Mₙ) (hX : X.IsSymm) (i : Fin n) :
    symmetricMatrixEigenvalues X hX i = hX.theorem7_3_isHermitian_of_real.eigenvalues i := by
  first
  | exact _root_.symmetricMatrixEigenvalues_apply
  | exact _root_.symmetricMatrixEigenvalues_apply (X := X) (hX := hX) (i := i)
  | solve | apply _root_.symmetricMatrixEigenvalues_apply <;> assumption
  | solve | symm; apply _root_.symmetricMatrixEigenvalues_apply <;> assumption

#print axioms recovered_5

noncomputable def recovered_6 (U : Matrix.orthogonalGroup (Fin n) ℝ) :
    (Fin n → ℝ) → Mₙ :=
  fun x ↦ (U : Mₙ) * Matrix.diagonal x * (U : Mₙ)ᵀ

                                                                                   
                         
                                                                                

example : @recovered_6 = (by first | exact @_root_.orthogonalDiagonalMap | (apply _root_.orthogonalDiagonalMap <;> assumption) | (intros; apply _root_.orthogonalDiagonalMap <;> assumption)) := rfl
#print axioms recovered_6

@[simp] theorem recovered_7
    (U : Matrix.orthogonalGroup (Fin n) ℝ) (x : Fin n → ℝ) :
    orthogonalDiagonalMap U x = (U : Mₙ) * Matrix.diagonal x * (U : Mₙ)ᵀ := by
  first
  | exact _root_.orthogonalDiagonalMap_apply
  | exact _root_.orthogonalDiagonalMap_apply (U := U) (x := x)
  | solve | apply _root_.orthogonalDiagonalMap_apply <;> assumption
  | solve | symm; apply _root_.orthogonalDiagonalMap_apply <;> assumption

#print axioms recovered_7

noncomputable def recovered_8 (U : Matrix.orthogonalGroup (Fin n) ℝ) :
    EuclideanSpace ℝ (Fin n) → Mₙ :=
  fun x ↦ orthogonalDiagonalMap U x.ofLp

                                                                                         
                      

example : @recovered_8 = (by first | exact @_root_.orthogonalDiagonalMapEuclidean | (apply _root_.orthogonalDiagonalMapEuclidean <;> assumption) | (intros; apply _root_.orthogonalDiagonalMapEuclidean <;> assumption)) := rfl
#print axioms recovered_8

noncomputable def recovered_9 (f : (Fin n → ℝ) → EReal) : Mₙ → EReal :=
  fun X ↦ if hX : X.IsSymm then f (symmetricMatrixEigenvalues X hX) else ⊤

                                                                                                
                                                            
                                                                                        
                            

example : @recovered_9 = (by first | exact @_root_.symmetricSpectralLift | (apply _root_.symmetricSpectralLift <;> assumption) | (intros; apply _root_.symmetricSpectralLift <;> assumption)) := rfl
#print axioms recovered_9

theorem recovered_10
    (f : (Fin n → ℝ) → EReal) (X : Mₙ) (hX : X.IsSymm) :
    symmetricSpectralLift f X = f (symmetricMatrixEigenvalues X hX) := by
  first
  | exact _root_.symmetricSpectralLift_apply_of_isSymm
  | exact _root_.symmetricSpectralLift_apply_of_isSymm (f := f) (X := X) (hX := hX)
  | solve | apply _root_.symmetricSpectralLift_apply_of_isSymm <;> assumption
  | solve | symm; apply _root_.symmetricSpectralLift_apply_of_isSymm <;> assumption

#print axioms recovered_10

theorem recovered_11
    (f : (Fin n → ℝ) → EReal) (X : Mₙ) (hX : ¬ X.IsSymm) :
    symmetricSpectralLift f X = ⊤ := by
  first
  | exact _root_.symmetricSpectralLift_apply_of_not_isSymm
  | exact _root_.symmetricSpectralLift_apply_of_not_isSymm (f := f) (X := X) (hX := hX)
  | solve | apply _root_.symmetricSpectralLift_apply_of_not_isSymm <;> assumption
  | solve | symm; apply _root_.symmetricSpectralLift_apply_of_not_isSymm <;> assumption

#print axioms recovered_11

theorem recovered_12
    (U : Matrix.orthogonalGroup (Fin n) ℝ) {X : Mₙ} (hX : X.IsSymm) :
    (((U : Mₙ)ᵀ) * X * (U : Mₙ)).IsSymm := by
  first
  | exact _root_.orthogonal_conjugate_isSymm
  | exact _root_.orthogonal_conjugate_isSymm (U := U) (X := X) (hX := hX)
  | solve | apply _root_.orthogonal_conjugate_isSymm <;> assumption
  | solve | symm; apply _root_.orthogonal_conjugate_isSymm <;> assumption

#print axioms recovered_12

lemma recovered_13 :
    ∃ σ : Equiv.Perm (Fin n), ∀ X : Mₙ, ∀ hX : X.IsSymm,
      symmetricMatrixEigenvalues X hX =
        symmetricEigenvalues ⟨X, by
          simpa [mem_symmetricMatrices_iff, Matrix.IsSymm] using hX⟩ ∘ σ := by
  first
  | exact _root_.symmetricMatrixEigenvalues_eq_symmetric_eigenvalue_function_comp_perm
  | solve | apply _root_.symmetricMatrixEigenvalues_eq_symmetric_eigenvalue_function_comp_perm <;> assumption
  | solve | symm; apply _root_.symmetricMatrixEigenvalues_eq_symmetric_eigenvalue_function_comp_perm <;> assumption

#print axioms recovered_13

lemma recovered_14
    (U : Matrix.orthogonalGroup (Fin n) ℝ) (A : Mₙ) :
    ‖(U : Mₙ)ᵀ * A * (U : Mₙ)‖ = ‖A‖ := by
  first
  | exact _root_.frobenius_norm_orthogonal_conjugate_eq
  | exact _root_.frobenius_norm_orthogonal_conjugate_eq (U := U) (A := A)
  | solve | apply _root_.frobenius_norm_orthogonal_conjugate_eq <;> assumption
  | solve | symm; apply _root_.frobenius_norm_orthogonal_conjugate_eq <;> assumption

#print axioms recovered_14

lemma recovered_15
    (f : (Fin n → ℝ) → EReal) (hf_perm : IsPermutationSymmetricFunction f)
    (x : Fin n → ℝ) :
    (f ∘ symmetricEigenvalues) ⟨Matrix.diagonal x, diagonal_mem_symmetricMatrices x⟩ = f x := by
  first
  | exact _root_.symmetric_spectral_diagonal_pullback_eq
  | exact _root_.symmetric_spectral_diagonal_pullback_eq (f := f) (hf_perm := hf_perm) (x := x)
  | solve | apply _root_.symmetric_spectral_diagonal_pullback_eq <;> assumption
  | solve | symm; apply _root_.symmetric_spectral_diagonal_pullback_eq <;> assumption

#print axioms recovered_15

lemma recovered_16
    (A : Matrix.orthogonalGroup (Fin n) ℝ) (y z : Fin n → ℝ) :
    dotProduct y ((A : Mₙ).transpose.mulVec z) =
      dotProduct (A • y) z := by
  first
  | exact _root_.dotProduct_transpose_mulVec_eq_dotProduct_smul
  | exact _root_.dotProduct_transpose_mulVec_eq_dotProduct_smul (A := A) (y := y) (z := z)
  | solve | apply _root_.dotProduct_transpose_mulVec_eq_dotProduct_smul <;> assumption
  | solve | symm; apply _root_.dotProduct_transpose_mulVec_eq_dotProduct_smul <;> assumption

#print axioms recovered_16

lemma recovered_17
    (A : Matrix.orthogonalGroup (Fin n) ℝ) (z : Fin n → ℝ) :
    (A : Mₙ).mulVec ((A : Mₙ).transpose.mulVec z) = z := by
  first
  | exact _root_.orthogonal_mulVec_transpose_mulVec
  | exact _root_.orthogonal_mulVec_transpose_mulVec (A := A) (z := z)
  | solve | apply _root_.orthogonal_mulVec_transpose_mulVec <;> assumption
  | solve | symm; apply _root_.orthogonal_mulVec_transpose_mulVec <;> assumption

#print axioms recovered_17

private lemma recovered_18
    (A : Matrix.orthogonalGroup (Fin n) ℝ) (x : Fin n → ℝ) :
    ((A : Mₙ).transpose).mulVec ((A : Mₙ).mulVec x) = x := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap07.Theorem_7_3.0.theorem7_3_orthogonal_transpose_mulVec_mulVec")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap07.Theorem_7_3.0.theorem7_3_orthogonal_transpose_mulVec_mulVec") (A := A) (x := x)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap07.Theorem_7_3.0.theorem7_3_orthogonal_transpose_mulVec_mulVec") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap07.Theorem_7_3.0.theorem7_3_orthogonal_transpose_mulVec_mulVec") <;> assumption

#print axioms recovered_18

lemma recovered_19
    (A : Matrix.orthogonalGroup (Fin n) ℝ) (f : (Fin n → ℝ) → EReal)
    (y : Fin n → ℝ) :
    Set.range
        (fun x : Fin n → ℝ ↦
          (((dotProductEquiv ℝ (Fin n) y) x : ℝ) : EReal) - f (A • x)) =
      Set.range
        (fun z : Fin n → ℝ ↦
          (((dotProductEquiv ℝ (Fin n) (A • y)) z : ℝ) : EReal) - f z) := by
  first
  | exact _root_.conjugate_integrand_range_precompose_orthogonal_eq
  | exact _root_.conjugate_integrand_range_precompose_orthogonal_eq (A := A) (f := f) (y := y)
  | solve | apply _root_.conjugate_integrand_range_precompose_orthogonal_eq <;> assumption
  | solve | symm; apply _root_.conjugate_integrand_range_precompose_orthogonal_eq <;> assumption

#print axioms recovered_19

lemma recovered_20
    (A : Matrix.orthogonalGroup (Fin n) ℝ) (f : (Fin n → ℝ) → EReal)
    (y : Fin n → ℝ) :
    conjugate_function (fun x : Fin n → ℝ ↦ f (A • x))
        (dotProductEquiv ℝ (Fin n) y) =
      conjugate_function f (dotProductEquiv ℝ (Fin n) (A • y)) := by
  first
  | exact _root_.conjugate_function_precompose_orthogonal_eq
  | exact _root_.conjugate_function_precompose_orthogonal_eq (A := A) (f := f) (y := y)
  | solve | apply _root_.conjugate_function_precompose_orthogonal_eq <;> assumption
  | solve | symm; apply _root_.conjugate_function_precompose_orthogonal_eq <;> assumption

#print axioms recovered_20

lemma recovered_21
    (f : (Fin n → ℝ) → EReal) (hf_perm : IsPermutationSymmetricFunction f)
    (hf_convex : is_convex_function f) :
    IsPermutationSymmetricFunction
      (fun x : Fin n → ℝ ↦ conjugate_function f (dotProductEquiv ℝ (Fin n) x)) := by
  first
  | exact _root_.dotProduct_conjugate_profile_is_permutation_symmetric
  | exact _root_.dotProduct_conjugate_profile_is_permutation_symmetric (f := f) (hf_perm := hf_perm) (hf_convex := hf_convex)
  | solve | apply _root_.dotProduct_conjugate_profile_is_permutation_symmetric <;> assumption
  | solve | symm; apply _root_.dotProduct_conjugate_profile_is_permutation_symmetric <;> assumption

#print axioms recovered_21

lemma recovered_22
    (f : (Fin n → ℝ) → EReal) :
    (fun x : Fin n → ℝ ↦
      conjugate_function
        (fun z : Fin n → ℝ ↦ conjugate_function f (dotProductEquiv ℝ (Fin n) z))
        (dotProductEquiv ℝ (Fin n) x)) =
      biconjugate_function f := by
  first
  | exact _root_.dotProduct_conjugate_profile_biconjugate_eq
  | exact _root_.dotProduct_conjugate_profile_biconjugate_eq (f := f)
  | solve | apply _root_.dotProduct_conjugate_profile_biconjugate_eq <;> assumption
  | solve | symm; apply _root_.dotProduct_conjugate_profile_biconjugate_eq <;> assumption

#print axioms recovered_22

lemma recovered_23
    (f : (Fin n → ℝ) → EReal) (hf_perm : IsPermutationSymmetricFunction f)
    (hf_closed : LowerSemicontinuous f) (hf_convex : is_convex_function f) :
    LowerSemicontinuous (fun Y : 𝕊 ↦ f (symmetricEigenvalues Y)) ∧
      is_convex_function (fun Y : 𝕊 ↦ f (symmetricEigenvalues Y)) := by
  first
  | exact _root_.symmetric_spectral_function_closed_convex_on_subtype
  | exact _root_.symmetric_spectral_function_closed_convex_on_subtype (f := f) (hf_perm := hf_perm) (hf_closed := hf_closed) (hf_convex := hf_convex)
  | solve | apply _root_.symmetric_spectral_function_closed_convex_on_subtype <;> assumption
  | solve | symm; apply _root_.symmetric_spectral_function_closed_convex_on_subtype <;> assumption

#print axioms recovered_23

lemma recovered_24
    (f : (Fin n → ℝ) → EReal) (hf_perm : IsPermutationSymmetricFunction f) :
    IsProperExtendedRealFunction (fun Y : 𝕊 ↦ f (symmetricEigenvalues Y)) := by
  first
  | exact _root_.symmetric_spectral_function_proper_on_subtype
  | exact _root_.symmetric_spectral_function_proper_on_subtype (f := f) (hf_perm := hf_perm)
  | solve | apply _root_.symmetric_spectral_function_proper_on_subtype <;> assumption
  | solve | symm; apply _root_.symmetric_spectral_function_proper_on_subtype <;> assumption

#print axioms recovered_24

lemma recovered_25
    (f : (Fin n → ℝ) → EReal) (hf_perm : IsPermutationSymmetricFunction f)
    (hf_closed : LowerSemicontinuous f) (hf_convex : is_convex_function f) :
    IsProperExtendedRealFunction (fun y : EuclideanSpace ℝ (Fin n) ↦ f y.ofLp) ∧
      LowerSemicontinuous (fun y : EuclideanSpace ℝ (Fin n) ↦ f y.ofLp) ∧
      is_convex_function (fun y : EuclideanSpace ℝ (Fin n) ↦ f y.ofLp) := by
  first
  | exact _root_.theorem7_3_euclidean_pullback_proper_closed_convex
  | exact _root_.theorem7_3_euclidean_pullback_proper_closed_convex (f := f) (hf_perm := hf_perm) (hf_closed := hf_closed) (hf_convex := hf_convex)
  | solve | apply _root_.theorem7_3_euclidean_pullback_proper_closed_convex <;> assumption
  | solve | symm; apply _root_.theorem7_3_euclidean_pullback_proper_closed_convex <;> assumption

#print axioms recovered_25

lemma recovered_26
    (f : (Fin n → ℝ) → EReal) (hf_perm : IsPermutationSymmetricFunction f)
    (x : Fin n → ℝ) :
    symmetricSpectralLift f (Matrix.diagonal x) = f x := by
  first
  | exact _root_.symmetricSpectralLift_diagonal_eq
  | exact _root_.symmetricSpectralLift_diagonal_eq (f := f) (hf_perm := hf_perm) (x := x)
  | solve | apply _root_.symmetricSpectralLift_diagonal_eq <;> assumption
  | solve | symm; apply _root_.symmetricSpectralLift_diagonal_eq <;> assumption

#print axioms recovered_26

lemma recovered_27
    (f : (Fin n → ℝ) → EReal) (hf_perm : IsPermutationSymmetricFunction f)
    (X : Mₙ) (hX : X.IsSymm) :
    symmetricSpectralLift f X =
      f (symmetricEigenvalues ⟨X, by simpa [mem_symmetricMatrices_iff, Matrix.IsSymm] using hX⟩) := by
  first
  | exact _root_.symmetricSpectralLift_apply_subtype_eq
  | exact _root_.symmetricSpectralLift_apply_subtype_eq (f := f) (hf_perm := hf_perm) (X := X) (hX := hX)
  | solve | apply _root_.symmetricSpectralLift_apply_subtype_eq <;> assumption
  | solve | symm; apply _root_.symmetricSpectralLift_apply_subtype_eq <;> assumption

#print axioms recovered_27

lemma recovered_28
    (f : (Fin n → ℝ) → EReal) (hf_perm : IsPermutationSymmetricFunction f)
    (X : Mₙ) (hX : X.IsSymm) (Y : 𝕊) :
    proximal_objective (fun Z : 𝕊 ↦ f (symmetricEigenvalues Z))
        ⟨X, by simpa [mem_symmetricMatrices_iff, Matrix.IsSymm] using hX⟩ Y =
      proximal_objective (symmetricSpectralLift f) X (Y : Mₙ) := by
  first
  | exact _root_.subtype_proximal_objective_eq_ambient
  | exact _root_.subtype_proximal_objective_eq_ambient (f := f) (hf_perm := hf_perm) (X := X) (hX := hX) (Y := Y)
  | solve | apply _root_.subtype_proximal_objective_eq_ambient <;> assumption
  | solve | symm; apply _root_.subtype_proximal_objective_eq_ambient <;> assumption

#print axioms recovered_28

lemma recovered_29
    (f : (Fin n → ℝ) → EReal) (hf_perm : IsPermutationSymmetricFunction f)
    (X : Mₙ) (hX : X.IsSymm) :
    prox[symmetricSpectralLift f] X =
      ((↑) '' prox[fun Y : 𝕊 ↦ f (symmetricEigenvalues Y)]
        ⟨X, by simpa [mem_symmetricMatrices_iff, Matrix.IsSymm] using hX⟩) := by
  first
  | exact _root_.prox_symmetricSpectralLift_eq_subtype_image
  | exact _root_.prox_symmetricSpectralLift_eq_subtype_image (f := f) (hf_perm := hf_perm) (X := X) (hX := hX)
  | solve | apply _root_.prox_symmetricSpectralLift_eq_subtype_image <;> assumption
  | solve | symm; apply _root_.prox_symmetricSpectralLift_eq_subtype_image <;> assumption

#print axioms recovered_29

private lemma recovered_30
    (U : Matrix.orthogonalGroup (Fin n) ℝ) (A : Mₙ) :
    Matrix.charpoly ((U : Mₙ)ᵀ * A * (U : Mₙ)) = Matrix.charpoly A := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap07.Theorem_7_3.0.orthogonal_conjugate_charpoly")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap07.Theorem_7_3.0.orthogonal_conjugate_charpoly") (U := U) (A := A)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap07.Theorem_7_3.0.orthogonal_conjugate_charpoly") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap07.Theorem_7_3.0.orthogonal_conjugate_charpoly") <;> assumption

#print axioms recovered_30

lemma recovered_31
    (U : Matrix.orthogonalGroup (Fin n) ℝ) (A : Mₙ) :
    ((U : Mₙ)ᵀ * A * (U : Mₙ)).IsSymm ↔ A.IsSymm := by
  first
  | exact _root_.orthogonal_conjugate_isSymm_iff
  | exact _root_.orthogonal_conjugate_isSymm_iff (U := U) (A := A)
  | solve | apply _root_.orthogonal_conjugate_isSymm_iff <;> assumption
  | solve | symm; apply _root_.orthogonal_conjugate_isSymm_iff <;> assumption

#print axioms recovered_31

lemma recovered_32
    (U : Matrix.orthogonalGroup (Fin n) ℝ) {A : Mₙ} (hA : A.IsSymm) :
    symmetricMatrixEigenvalues ((U : Mₙ)ᵀ * A * (U : Mₙ))
        ((orthogonal_conjugate_isSymm_iff U A).2 hA) =
      symmetricMatrixEigenvalues A hA := by
  first
  | exact _root_.symmetricMatrixEigenvalues_orthogonal_conjugate_eq
  | exact _root_.symmetricMatrixEigenvalues_orthogonal_conjugate_eq (U := U) (A := A) (hA := hA)
  | solve | apply _root_.symmetricMatrixEigenvalues_orthogonal_conjugate_eq <;> assumption
  | solve | symm; apply _root_.symmetricMatrixEigenvalues_orthogonal_conjugate_eq <;> assumption

#print axioms recovered_32

lemma recovered_33
    (f : (Fin n → ℝ) → EReal)
    (U : Matrix.orthogonalGroup (Fin n) ℝ) (A : Mₙ) :
    symmetricSpectralLift f ((U : Mₙ)ᵀ * A * (U : Mₙ)) = symmetricSpectralLift f A := by
  first
  | exact _root_.symmetricSpectralLift_orthogonal_conjugate_eq
  | exact _root_.symmetricSpectralLift_orthogonal_conjugate_eq (f := f) (U := U) (A := A)
  | solve | apply _root_.symmetricSpectralLift_orthogonal_conjugate_eq <;> assumption
  | solve | symm; apply _root_.symmetricSpectralLift_orthogonal_conjugate_eq <;> assumption

#print axioms recovered_33

lemma recovered_34
    (U : Matrix.orthogonalGroup (Fin n) ℝ) (d : Fin n → ℝ) :
    (U : Mₙ)ᵀ * orthogonalDiagonalMap U d * (U : Mₙ) = Matrix.diagonal d := by
  first
  | exact _root_.orthogonal_conjugate_orthogonalDiagonalMap_eq_diagonal
  | exact _root_.orthogonal_conjugate_orthogonalDiagonalMap_eq_diagonal (U := U) (d := d)
  | solve | apply _root_.orthogonal_conjugate_orthogonalDiagonalMap_eq_diagonal <;> assumption
  | solve | symm; apply _root_.orthogonal_conjugate_orthogonalDiagonalMap_eq_diagonal <;> assumption

#print axioms recovered_34

lemma recovered_35
    (f : (Fin n → ℝ) → EReal) (U : Matrix.orthogonalGroup (Fin n) ℝ)
    (d : Fin n → ℝ) (Z : Mₙ) :
    proximal_objective (symmetricSpectralLift f) (orthogonalDiagonalMap U d) Z =
      proximal_objective (symmetricSpectralLift f) (Matrix.diagonal d)
        ((U : Mₙ)ᵀ * Z * (U : Mₙ)) := by
  first
  | exact _root_.proximal_objective_symmetricSpectralLift_orthogonal_conjugate_eq
  | exact _root_.proximal_objective_symmetricSpectralLift_orthogonal_conjugate_eq (f := f) (U := U) (d := d) (Z := Z)
  | solve | apply _root_.proximal_objective_symmetricSpectralLift_orthogonal_conjugate_eq <;> assumption
  | solve | symm; apply _root_.proximal_objective_symmetricSpectralLift_orthogonal_conjugate_eq <;> assumption

#print axioms recovered_35

lemma recovered_36
    (f : (Fin n → ℝ) → EReal) (U : Matrix.orthogonalGroup (Fin n) ℝ)
    (d : Fin n → ℝ) (Z : Mₙ) :
    Z ∈ prox[symmetricSpectralLift f] (orthogonalDiagonalMap U d) ↔
      ((U : Mₙ)ᵀ * Z * (U : Mₙ)) ∈ prox[symmetricSpectralLift f] (Matrix.diagonal d) := by
  first
  | exact _root_.mem_prox_symmetricSpectralLift_orthogonal_conjugate_iff
  | exact _root_.mem_prox_symmetricSpectralLift_orthogonal_conjugate_iff (f := f) (U := U) (d := d) (Z := Z)
  | solve | apply _root_.mem_prox_symmetricSpectralLift_orthogonal_conjugate_iff <;> assumption
  | solve | symm; apply _root_.mem_prox_symmetricSpectralLift_orthogonal_conjugate_iff <;> assumption

#print axioms recovered_36

lemma recovered_37
    (f : (Fin n → ℝ) → EReal) (hf_perm : IsPermutationSymmetricFunction f)
    (d w : Fin n → ℝ)
    (hdiag :
      Matrix.diagonal w ∈ prox[symmetricSpectralLift f] (Matrix.diagonal d)) :
    WithLp.toLp (p := (2 : ENNReal)) w ∈
      prox[fun y : EuclideanSpace ℝ (Fin n) ↦ f y.ofLp]
        (WithLp.toLp (p := (2 : ENNReal)) d) := by
  first
  | exact _root_.diagonal_mem_prox_euclidean_of_mem_prox_symmetricSpectralLift
  | exact _root_.diagonal_mem_prox_euclidean_of_mem_prox_symmetricSpectralLift (f := f) (hf_perm := hf_perm) (d := d) (w := w) (hdiag := hdiag)
  | solve | apply _root_.diagonal_mem_prox_euclidean_of_mem_prox_symmetricSpectralLift <;> assumption
  | solve | symm; apply _root_.diagonal_mem_prox_euclidean_of_mem_prox_symmetricSpectralLift <;> assumption

#print axioms recovered_37

def recovered_38 (i : Fin n) : Fin n → ℝ :=
  fun j ↦ if j = i then -1 else 1

                                                                                             

example : @recovered_38 = (by first | exact @_root_.coordinate_sign_pattern | (apply _root_.coordinate_sign_pattern <;> assumption) | (intros; apply _root_.coordinate_sign_pattern <;> assumption)) := rfl
#print axioms recovered_38

noncomputable def recovered_39 (i : Fin n) : Matrix.orthogonalGroup (Fin n) ℝ := by
  let s : Fin n → ℝ := coordinate_sign_pattern i
  have hsq : ∀ j : Fin n, s j * s j = 1 := by
    intro j
    by_cases hj : j = i <;> simp [s, coordinate_sign_pattern, hj]
  refine ⟨Matrix.diagonal s, ?_⟩
  refine (Matrix.mem_orthogonalGroup_iff (A := Matrix.diagonal s) (R := ℝ)).2 ?_
  calc
    Matrix.diagonal s * (Matrix.diagonal s)ᵀ = Matrix.diagonal s * Matrix.diagonal s := by
      simp
    _ = Matrix.diagonal (fun j ↦ s j * s j) := by
      rw [Matrix.diagonal_mul_diagonal]
    _ = 1 := by
      ext j k
      by_cases hjk : j = k
      · subst hjk
        simp [hsq]
      · simp [hjk]

                                                                                  

example : @recovered_39 = (by first | exact @_root_.coordinateSignFlip | (apply _root_.coordinateSignFlip <;> assumption) | (intros; apply _root_.coordinateSignFlip <;> assumption)) := rfl
#print axioms recovered_39

lemma recovered_40
    (i : Fin n) (d : Fin n → ℝ) :
    orthogonalDiagonalMap (coordinateSignFlip i) d = Matrix.diagonal d := by
  first
  | exact _root_.coordinateSignFlip_fixes_diagonal
  | exact _root_.coordinateSignFlip_fixes_diagonal (i := i) (d := d)
  | solve | apply _root_.coordinateSignFlip_fixes_diagonal <;> assumption
  | solve | symm; apply _root_.coordinateSignFlip_fixes_diagonal <;> assumption

#print axioms recovered_40

lemma recovered_41
    (i : Fin n) (W : Mₙ) (j k : Fin n) :
    ((((coordinateSignFlip i : Matrix.orthogonalGroup (Fin n) ℝ) : Mₙ) * W *
      (((coordinateSignFlip i : Matrix.orthogonalGroup (Fin n) ℝ) : Mₙ)ᵀ)) j k) =
      coordinate_sign_pattern i j * W j k * coordinate_sign_pattern i k := by
  first
  | exact _root_.coordinateSignFlip_conjugate_apply
  | exact _root_.coordinateSignFlip_conjugate_apply (i := i) (W := W) (j := j) (k := k)
  | solve | apply _root_.coordinateSignFlip_conjugate_apply <;> assumption
  | solve | symm; apply _root_.coordinateSignFlip_conjugate_apply <;> assumption

#print axioms recovered_41

lemma recovered_42
    (W : Mₙ)
    (hfix : ∀ i : Fin n,
      (((coordinateSignFlip i : Matrix.orthogonalGroup (Fin n) ℝ) : Mₙ) * W *
        (((coordinateSignFlip i : Matrix.orthogonalGroup (Fin n) ℝ) : Mₙ)ᵀ)) = W) :
    W = Matrix.diagonal (fun i ↦ W i i) := by
  first
  | exact _root_.eq_diagonal_of_fixed_by_coordinateSignFlip
  | exact _root_.eq_diagonal_of_fixed_by_coordinateSignFlip (W := W) (hfix := hfix)
  | solve | apply _root_.eq_diagonal_of_fixed_by_coordinateSignFlip <;> assumption
  | solve | symm; apply _root_.eq_diagonal_of_fixed_by_coordinateSignFlip <;> assumption

#print axioms recovered_42

lemma recovered_43
    (f : (Fin n → ℝ) → EReal) (hf_perm : IsPermutationSymmetricFunction f)
    (hf_closed : LowerSemicontinuous f) (hf_convex : is_convex_function f)
    (d : Fin n → ℝ) {W : Mₙ}
    (hW : W ∈ prox[symmetricSpectralLift f] (Matrix.diagonal d)) :
    ∃ w : Fin n → ℝ, W = Matrix.diagonal w := by
  first
  | exact _root_.diagonal_basis_prox_is_diagonal
  | exact _root_.diagonal_basis_prox_is_diagonal (f := f) (hf_perm := hf_perm) (hf_closed := hf_closed) (hf_convex := hf_convex) (d := d) (W := W) (hW := hW)
  | solve | apply _root_.diagonal_basis_prox_is_diagonal <;> assumption
  | solve | symm; apply _root_.diagonal_basis_prox_is_diagonal <;> assumption

#print axioms recovered_43

theorem recovered_44
    (f : (Fin n → ℝ) → EReal) (hf_perm : IsPermutationSymmetricFunction f)
    (hf_closed : LowerSemicontinuous f) (hf_convex : is_convex_function f)
    (X : Mₙ) (hX : X.IsSymm) (U : Matrix.orthogonalGroup (Fin n) ℝ)
    (hdiag : X = orthogonalDiagonalMap U (symmetricMatrixEigenvalues X hX)) :
    prox[symmetricSpectralLift f] X =
      orthogonalDiagonalMapEuclidean U ''
        prox[fun y : EuclideanSpace ℝ (Fin n) ↦ f y.ofLp]
          (WithLp.toLp (p := (2 : ENNReal)) (symmetricMatrixEigenvalues X hX)) := by
  first
  | exact _root_.prox_symmetricSpectralLift_eq_image_orthogonalDiagonalMap
  | exact _root_.prox_symmetricSpectralLift_eq_image_orthogonalDiagonalMap (f := f) (hf_perm := hf_perm) (hf_closed := hf_closed) (hf_convex := hf_convex) (X := X) (hX := hX) (U := U) (hdiag := hdiag)
  | solve | apply _root_.prox_symmetricSpectralLift_eq_image_orthogonalDiagonalMap <;> assumption
  | solve | symm; apply _root_.prox_symmetricSpectralLift_eq_image_orthogonalDiagonalMap <;> assumption

#print axioms recovered_44

theorem recovered_45
    {f : (Fin n → ℝ) → EReal} (hf_perm : IsPermutationSymmetricFunction f)
    (hf_closed : LowerSemicontinuous f) (hf_convex : is_convex_function f)
    {X : Mₙ} (hX : X.IsSymm) {U : Matrix.orthogonalGroup (Fin n) ℝ}
    (hdiag : X = orthogonalDiagonalMap U (symmetricMatrixEigenvalues X hX))
    {x : EuclideanSpace ℝ (Fin n)}
    (hprox : prox[fun y : EuclideanSpace ℝ (Fin n) ↦ f y.ofLp]
        (WithLp.toLp (p := (2 : ENNReal)) (symmetricMatrixEigenvalues X hX)) = {x}) :
    prox[symmetricSpectralLift f] X = {orthogonalDiagonalMapEuclidean U x} := by
  first
  | exact _root_.prox_symmetricSpectralLift_eq_singleton_orthogonalDiagonalMap
  | exact _root_.prox_symmetricSpectralLift_eq_singleton_orthogonalDiagonalMap (f := f) (hf_perm := hf_perm) (hf_closed := hf_closed) (hf_convex := hf_convex) (X := X) (hX := hX) (U := U) (hdiag := hdiag) (x := x) (hprox := hprox)
  | solve | apply _root_.prox_symmetricSpectralLift_eq_singleton_orthogonalDiagonalMap <;> assumption
  | solve | symm; apply _root_.prox_symmetricSpectralLift_eq_singleton_orthogonalDiagonalMap <;> assumption

#print axioms recovered_45
end


end


end Recovery_F_08bad0aac363ff673ab2dc47
