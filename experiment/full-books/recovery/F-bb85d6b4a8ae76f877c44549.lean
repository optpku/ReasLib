import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap07.Proposition_7_4
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Example_2_6
import FirstOrderMethodsOptimization_Beck_2017.Chap06.Theorem_6_24
import FirstOrderMethodsOptimization_Beck_2017.Chap07.Definition_7_14
import FirstOrderMethodsOptimization_Beck_2017.Chap07.Definition_7_4
import FirstOrderMethodsOptimization_Beck_2017.Chap07.Theorem_7_3
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_bb85d6b4a8ae76f877c44549







                                                                               

open Matrix

noncomputable section

section

variable {n : ℕ}

local notation "Mₙ" => Matrix (Fin n) (Fin n) ℝ
local notation "Eₙ" => EuclideanSpace ℝ (Fin n)
local notation "𝕊" => symmetricMatrices n
local notation "symmetricEigenvalues" => symmetric_eigenvalue_function


local instance recovered_0 : NormedAddCommGroup Mₙ :=
  Matrix.frobeniusNormedAddCommGroup

example : @recovered_0 = (by first | exact @_root_.proposition7_4_frobeniusNormedAddCommGroup | (apply _root_.proposition7_4_frobeniusNormedAddCommGroup <;> assumption) | (intros; apply _root_.proposition7_4_frobeniusNormedAddCommGroup <;> assumption)) := rfl
#print axioms recovered_0

local instance recovered_1 : NormedSpace ℝ Mₙ :=
  Matrix.frobeniusNormedSpace

example : @recovered_1 = (by first | exact @_root_.proposition7_4_frobeniusNormedSpace | (apply _root_.proposition7_4_frobeniusNormedSpace <;> assumption) | (intros; apply _root_.proposition7_4_frobeniusNormedSpace <;> assumption)) := rfl
#print axioms recovered_1

local instance recovered_2 : InnerProductSpace ℝ Mₙ :=
  Matrix.frobeniusInnerProductSpace

                                                                                        
                                                                                               
                                                                                               
                                                                                         
                                                                         
                                                                                      
                                                                                        
                                                    

                                                                                 

example : @recovered_2 = (by first | exact @_root_.proposition7_4_frobeniusInnerProductSpace | (apply _root_.proposition7_4_frobeniusInnerProductSpace <;> assumption) | (intros; apply _root_.proposition7_4_frobeniusInnerProductSpace <;> assumption)) := rfl
#print axioms recovered_2

noncomputable def recovered_3
    (U : Matrix.orthogonalGroup (Fin n) ℝ) :
    (Fin n → ℝ) → 𝕊 :=
  fun x ↦
    ⟨orthogonalDiagonalMap U x, by
      rw [mem_symmetricMatrices_iff]
      simp [orthogonalDiagonalMap_apply, Matrix.transpose_mul, mul_assoc]⟩

                                                                                              
                                     

example : @recovered_3 = (by first | exact @_root_.orthogonalDiagonalMapToSymmetric | (apply _root_.orthogonalDiagonalMapToSymmetric <;> assumption) | (intros; apply _root_.orthogonalDiagonalMapToSymmetric <;> assumption)) := rfl
#print axioms recovered_3

@[simp] theorem recovered_4
    (U : Matrix.orthogonalGroup (Fin n) ℝ) (x : Fin n → ℝ) :
    ((orthogonalDiagonalMapToSymmetric U x : 𝕊) : Mₙ) = orthogonalDiagonalMap U x := by
  first
  | exact _root_.orthogonalDiagonalMapToSymmetric_coe
  | exact _root_.orthogonalDiagonalMapToSymmetric_coe (U := U) (x := x)
  | solve | apply _root_.orthogonalDiagonalMapToSymmetric_coe <;> assumption
  | solve | symm; apply _root_.orthogonalDiagonalMapToSymmetric_coe <;> assumption

#print axioms recovered_4

noncomputable def recovered_5
    (U : Matrix.orthogonalGroup (Fin n) ℝ) :
    Eₙ → 𝕊 :=
  fun x ↦
    ⟨orthogonalDiagonalMapEuclidean U x, by
      rw [mem_symmetricMatrices_iff]
      simp [orthogonalDiagonalMapEuclidean, orthogonalDiagonalMap_apply, Matrix.transpose_mul,
        mul_assoc]⟩

                                                                                             
                                                        

example : @recovered_5 = (by first | exact @_root_.orthogonalDiagonalMapEuclideanToSymmetric | (apply _root_.orthogonalDiagonalMapEuclideanToSymmetric <;> assumption) | (intros; apply _root_.orthogonalDiagonalMapEuclideanToSymmetric <;> assumption)) := rfl
#print axioms recovered_5

@[simp] theorem recovered_6
    (U : Matrix.orthogonalGroup (Fin n) ℝ) (x : Eₙ) :
    ((orthogonalDiagonalMapEuclideanToSymmetric U x : 𝕊) : Mₙ) =
      orthogonalDiagonalMapEuclidean U x := by
  first
  | exact _root_.orthogonalDiagonalMapEuclideanToSymmetric_coe
  | exact _root_.orthogonalDiagonalMapEuclideanToSymmetric_coe (U := U) (x := x)
  | solve | apply _root_.orthogonalDiagonalMapEuclideanToSymmetric_coe <;> assumption
  | solve | symm; apply _root_.orthogonalDiagonalMapEuclideanToSymmetric_coe <;> assumption

#print axioms recovered_6

lemma recovered_7
    {C : Set (Fin n → ℝ)} (hC_perm : IsPermutationSymmetricFunction (extendedIndicator C))
    (Y : 𝕊) :
    extendedIndicator C (_root_.symmetricEigenvalues_7_23 Y) =
      extendedIndicator C (symmetric_eigenvalue_function Y) := by
  first
  | exact _root_.extendedIndicator_symmetricEigenvalues_eq
  | exact _root_.extendedIndicator_symmetricEigenvalues_eq (C := C) (hC_perm := hC_perm) (Y := Y)
  | solve | apply _root_.extendedIndicator_symmetricEigenvalues_eq <;> assumption
  | solve | symm; apply _root_.extendedIndicator_symmetricEigenvalues_eq <;> assumption

#print axioms recovered_7

lemma recovered_8
    {T : Set 𝕊} {C : Set (Fin n → ℝ)} (hTC : IsAssociatedSymmetricSpectralSet T C) {Y : 𝕊} :
    Y ∈ T ↔ symmetric_eigenvalue_function Y ∈ C := by
  first
  | exact _root_.mem_associatedSymmetricSpectralSet_iff
  | exact _root_.mem_associatedSymmetricSpectralSet_iff (T := T) (C := C) (hTC := hTC) (Y := Y)
  | solve | apply _root_.mem_associatedSymmetricSpectralSet_iff <;> assumption
  | solve | symm; apply _root_.mem_associatedSymmetricSpectralSet_iff <;> assumption

#print axioms recovered_8

lemma recovered_9
    {T : Set 𝕊} {C : Set (Fin n → ℝ)} (hTC : IsAssociatedSymmetricSpectralSet T C)
    (hC_nonempty : C.Nonempty) :
    T.Nonempty := by
  first
  | exact _root_.nonempty_associatedSymmetricSpectralSet_of_nonempty
  | exact _root_.nonempty_associatedSymmetricSpectralSet_of_nonempty (T := T) (C := C) (hTC := hTC) (hC_nonempty := hC_nonempty)
  | solve | apply _root_.nonempty_associatedSymmetricSpectralSet_of_nonempty <;> assumption
  | solve | symm; apply _root_.nonempty_associatedSymmetricSpectralSet_of_nonempty <;> assumption

#print axioms recovered_9

lemma recovered_10
    (C : Set (Fin n → ℝ)) :
    (fun y : Eₙ ↦ extendedIndicator C y.ofLp) =
      extendedIndicator (WithLp.toLp (p := (2 : ENNReal)) '' C) := by
  first
  | exact _root_.extendedIndicator_ofLp_eq_extendedIndicator_toLpImage
  | exact _root_.extendedIndicator_ofLp_eq_extendedIndicator_toLpImage (C := C)
  | solve | apply _root_.extendedIndicator_ofLp_eq_extendedIndicator_toLpImage <;> assumption
  | solve | symm; apply _root_.extendedIndicator_ofLp_eq_extendedIndicator_toLpImage <;> assumption

#print axioms recovered_10

lemma recovered_11
    (f : (Fin n → ℝ) → EReal) (hf_perm : IsPermutationSymmetricFunction f)
    (hf_closed : LowerSemicontinuous f) (hf_convex : is_convex_function f)
    (X : 𝕊) (U : Matrix.orthogonalGroup (Fin n) ℝ) (d : Fin n → ℝ)
    (hdiag : X = orthogonalDiagonalMapToSymmetric U d) :
    prox[fun Y : 𝕊 ↦ f (symmetricEigenvalues Y)] X =
      orthogonalDiagonalMapEuclideanToSymmetric U ''
        prox[fun y : Eₙ ↦ f y.ofLp] (WithLp.toLp (p := (2 : ENNReal)) d) := by
  first
  | exact _root_.prox_subtypeSpectral_eq_image_orthogonalDiagonalMapEuclideanToSymmetric
  | exact _root_.prox_subtypeSpectral_eq_image_orthogonalDiagonalMapEuclideanToSymmetric (f := f) (hf_perm := hf_perm) (hf_closed := hf_closed) (hf_convex := hf_convex) (X := X) (U := U) (d := d) (hdiag := hdiag)
  | solve | apply _root_.prox_subtypeSpectral_eq_image_orthogonalDiagonalMapEuclideanToSymmetric <;> assumption
  | solve | symm; apply _root_.prox_subtypeSpectral_eq_image_orthogonalDiagonalMapEuclideanToSymmetric <;> assumption

#print axioms recovered_11

theorem recovered_12
    {T : Set 𝕊} {C : Set (Fin n → ℝ)} (hTC : IsAssociatedSymmetricSpectralSet T C)
    (hC_closed : IsClosed C) (hC_convex : Convex ℝ C)
    (X : 𝕊) (U : Matrix.orthogonalGroup (Fin n) ℝ)
    (hdiag : X = orthogonalDiagonalMapToSymmetric U (symmetricEigenvalues X)) :
    P[T] X =
      orthogonalDiagonalMapEuclideanToSymmetric U ''
        P[WithLp.toLp (p := (2 : ENNReal)) '' C]
          (WithLp.toLp (p := (2 : ENNReal)) (symmetricEigenvalues X)) := by
  first
  | exact _root_.projection_mapping_eq_image_projection_mapping
  | exact _root_.projection_mapping_eq_image_projection_mapping (T := T) (C := C) (hTC := hTC) (hC_closed := hC_closed) (hC_convex := hC_convex) (X := X) (U := U) (hdiag := hdiag)
  | solve | apply _root_.projection_mapping_eq_image_projection_mapping <;> assumption
  | solve | symm; apply _root_.projection_mapping_eq_image_projection_mapping <;> assumption

#print axioms recovered_12
end


end


end Recovery_F_bb85d6b4a8ae76f877c44549
