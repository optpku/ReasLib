import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap07.Theorem_7_7
import FirstOrderMethodsOptimization_Beck_2017.Chap01.Definition_1_19
import FirstOrderMethodsOptimization_Beck_2017.Chap01.Definition_1_33
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Definition_2_6
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Theorem_2_6
import FirstOrderMethodsOptimization_Beck_2017.Chap06.Definition_6_1
import FirstOrderMethodsOptimization_Beck_2017.Chap06.Theorem_6_3
import FirstOrderMethodsOptimization_Beck_2017.Chap07.Definition_7_15
import FirstOrderMethodsOptimization_Beck_2017.Chap07.Definition_7_9
import FirstOrderMethodsOptimization_Beck_2017.Chap07.Proposition_7_5
import FirstOrderMethodsOptimization_Beck_2017.Chap07.Theorem_7_5
import FirstOrderMethodsOptimization_Beck_2017.Chap07.Theorem_7_6
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_da43f68ab94698fae3c402aa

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

variable {m n : ℕ}

local notation "𝕄" => Matrix (Fin m) (Fin n) ℝ
local notation "Mₘ" => Matrix (Fin m) (Fin m) ℝ
local notation "Mₙ" => Matrix (Fin n) (Fin n) ℝ

                                                                         

local instance : NormedAddCommGroup 𝕄 := Matrix.frobeniusNormedAddCommGroup

                                                                   

local instance : NormedSpace ℝ 𝕄 := Matrix.frobeniusNormedSpace

                                                                                  

local instance : InnerProductSpace ℝ 𝕄 := Matrix.frobeniusInnerProductSpace

                                                                                                

def recovered_3
    (U : Matrix.orthogonalGroup (Fin m) ℝ) (V : Matrix.orthogonalGroup (Fin n) ℝ) :
    EuclideanSpace ℝ (Fin (min m n)) → 𝕄 :=
  fun x ↦ orthogonalRectangularDiagonalMap U V x.ofLp

                                                                                          
                           

example : @recovered_3 = (by first | exact @_root_.orthogonalRectangularDiagonalMapEuclidean | (apply _root_.orthogonalRectangularDiagonalMapEuclidean <;> assumption) | (intros; apply _root_.orthogonalRectangularDiagonalMapEuclidean <;> assumption)) := rfl
#print axioms recovered_3

private lemma recovered_4 (x : Fin (min m n) → ℝ) :
    rectangularDiagonal x = rectangularDiagonalProfile x := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap07.Theorem_7_7.0.theorem7_7_rectangularDiagonal_eq_profile")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap07.Theorem_7_7.0.theorem7_7_rectangularDiagonal_eq_profile") (x := x)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap07.Theorem_7_7.0.theorem7_7_rectangularDiagonal_eq_profile") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap07.Theorem_7_7.0.theorem7_7_rectangularDiagonal_eq_profile") <;> assumption

#print axioms recovered_4

private lemma recovered_5
    (U : Matrix.orthogonalGroup (Fin m) ℝ) (V : Matrix.orthogonalGroup (Fin n) ℝ)
    (x : Fin (min m n) → ℝ) :
    orthogonalRectangularDiagonalMap U V x =
      orthogonalRectangularDiagonalProfileMap U V x := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap07.Theorem_7_7.0.theorem7_7_orthogonalRectangularDiagonalMap_eq_profileMap")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap07.Theorem_7_7.0.theorem7_7_orthogonalRectangularDiagonalMap_eq_profileMap") (U := U) (V := V) (x := x)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap07.Theorem_7_7.0.theorem7_7_orthogonalRectangularDiagonalMap_eq_profileMap") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap07.Theorem_7_7.0.theorem7_7_orthogonalRectangularDiagonalMap_eq_profileMap") <;> assumption

#print axioms recovered_5

lemma recovered_6
    (f : (Fin (min m n) → ℝ) → EReal) (hf_symm : Function.IsAbsolutelyPermutationSymmetric f)
    (hf_closed : LowerSemicontinuous f) (hf_convex : is_convex_function f) :
    IsProperExtendedRealFunction (f ∘ singular_value_function) ∧
      LowerSemicontinuous (f ∘ singular_value_function) ∧
      is_convex_function (f ∘ singular_value_function) := by
  first
  | exact _root_.matrixSpectralLift_proper_closed_convex
  | exact _root_.matrixSpectralLift_proper_closed_convex (f := f) (hf_symm := hf_symm) (hf_closed := hf_closed) (hf_convex := hf_convex)
  | solve | apply _root_.matrixSpectralLift_proper_closed_convex <;> assumption
  | solve | symm; apply _root_.matrixSpectralLift_proper_closed_convex <;> assumption

#print axioms recovered_6

private lemma recovered_7
    (f : (Fin (min m n) → ℝ) → EReal) (hf_symm : Function.IsAbsolutelyPermutationSymmetric f)
    (hf_closed : LowerSemicontinuous f) (hf_convex : is_convex_function f) :
    IsProperExtendedRealFunction (fun y : EuclideanSpace ℝ (Fin (min m n)) ↦ f y.ofLp) ∧
      LowerSemicontinuous (fun y : EuclideanSpace ℝ (Fin (min m n)) ↦ f y.ofLp) ∧
      is_convex_function (fun y : EuclideanSpace ℝ (Fin (min m n)) ↦ f y.ofLp) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap07.Theorem_7_7.0.euclidean_pullback_proper_closed_convex")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap07.Theorem_7_7.0.euclidean_pullback_proper_closed_convex") (f := f) (hf_symm := hf_symm) (hf_closed := hf_closed) (hf_convex := hf_convex)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap07.Theorem_7_7.0.euclidean_pullback_proper_closed_convex") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap07.Theorem_7_7.0.euclidean_pullback_proper_closed_convex") <;> assumption

#print axioms recovered_7

private lemma recovered_8
    (U U1 : Matrix.orthogonalGroup (Fin m) ℝ)
    (V V1 : Matrix.orthogonalGroup (Fin n) ℝ)
    (x : Fin (min m n) → ℝ) :
    ((U : Mₘ)ᵀ) * orthogonalRectangularDiagonalMap U1 V1 x * (V : Mₙ) =
      orthogonalRectangularDiagonalMap (U⁻¹ * U1) (V⁻¹ * V1) x := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap07.Theorem_7_7.0.theorem7_7_orthogonal_transport_orthogonalRectangularDiagonalMap_eq")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap07.Theorem_7_7.0.theorem7_7_orthogonal_transport_orthogonalRectangularDiagonalMap_eq") (U := U) (U1 := U1) (V := V) (V1 := V1) (x := x)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap07.Theorem_7_7.0.theorem7_7_orthogonal_transport_orthogonalRectangularDiagonalMap_eq") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap07.Theorem_7_7.0.theorem7_7_orthogonal_transport_orthogonalRectangularDiagonalMap_eq") <;> assumption

#print axioms recovered_8

private lemma recovered_9
    (U : Matrix.orthogonalGroup (Fin m) ℝ) (V : Matrix.orthogonalGroup (Fin n) ℝ)
    (x : Fin (min m n) → ℝ) :
    ((U : Mₘ)ᵀ) * orthogonalRectangularDiagonalMap U V x * (V : Mₙ) =
      rectangularDiagonal x := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap07.Theorem_7_7.0.theorem7_7_orthogonal_conjugate_rectangularDiagonal_eq")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap07.Theorem_7_7.0.theorem7_7_orthogonal_conjugate_rectangularDiagonal_eq") (U := U) (V := V) (x := x)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap07.Theorem_7_7.0.theorem7_7_orthogonal_conjugate_rectangularDiagonal_eq") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap07.Theorem_7_7.0.theorem7_7_orthogonal_conjugate_rectangularDiagonal_eq") <;> assumption

#print axioms recovered_9

private lemma recovered_10
    (U : Matrix.orthogonalGroup (Fin m) ℝ) (V : Matrix.orthogonalGroup (Fin n) ℝ)
    (Z : 𝕄) :
    singular_value_function (((U : Mₘ)ᵀ) * Z * (V : Mₙ)) = singular_value_function Z := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap07.Theorem_7_7.0.theorem7_7_singular_value_function_orthogonal_rectangular_eq")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap07.Theorem_7_7.0.theorem7_7_singular_value_function_orthogonal_rectangular_eq") (U := U) (V := V) (Z := Z)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap07.Theorem_7_7.0.theorem7_7_singular_value_function_orthogonal_rectangular_eq") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap07.Theorem_7_7.0.theorem7_7_singular_value_function_orthogonal_rectangular_eq") <;> assumption

#print axioms recovered_10

private lemma recovered_11
    (U : Matrix.orthogonalGroup (Fin m) ℝ) (V : Matrix.orthogonalGroup (Fin n) ℝ)
    (A : 𝕄) :
    ‖((U : Mₘ)ᵀ) * A * (V : Mₙ)‖ = ‖A‖ := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap07.Theorem_7_7.0.theorem7_7_frobenius_norm_orthogonal_rectangular_eq")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap07.Theorem_7_7.0.theorem7_7_frobenius_norm_orthogonal_rectangular_eq") (U := U) (V := V) (A := A)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap07.Theorem_7_7.0.theorem7_7_frobenius_norm_orthogonal_rectangular_eq") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap07.Theorem_7_7.0.theorem7_7_frobenius_norm_orthogonal_rectangular_eq") <;> assumption

#print axioms recovered_11

lemma recovered_12
    (f : (Fin (min m n) → ℝ) → EReal)
    (U : Matrix.orthogonalGroup (Fin m) ℝ) (V : Matrix.orthogonalGroup (Fin n) ℝ)
    (d : Fin (min m n) → ℝ) (Z : 𝕄) :
    proximal_objective (f ∘ singular_value_function) (orthogonalRectangularDiagonalMap U V d) Z =
      proximal_objective (f ∘ singular_value_function) (rectangularDiagonal d)
        (((U : Mₘ)ᵀ) * Z * (V : Mₙ)) := by
  first
  | exact _root_.proximal_objective_matrixSpectralLift_orthogonal_rectangular_eq
  | exact _root_.proximal_objective_matrixSpectralLift_orthogonal_rectangular_eq (f := f) (U := U) (V := V) (d := d) (Z := Z)
  | solve | apply _root_.proximal_objective_matrixSpectralLift_orthogonal_rectangular_eq <;> assumption
  | solve | symm; apply _root_.proximal_objective_matrixSpectralLift_orthogonal_rectangular_eq <;> assumption

#print axioms recovered_12

private lemma recovered_13 (x : Fin (min m n) → ℝ) :
    Matrix.trace ((rectangularDiagonal x)ᵀ * rectangularDiagonal x) = ∑ i, x i ^ 2 := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap07.Theorem_7_7.0.theorem7_7_rectangularDiagonal_trace_sum_sq")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap07.Theorem_7_7.0.theorem7_7_rectangularDiagonal_trace_sum_sq") (x := x)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap07.Theorem_7_7.0.theorem7_7_rectangularDiagonal_trace_sum_sq") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap07.Theorem_7_7.0.theorem7_7_rectangularDiagonal_trace_sum_sq") <;> assumption

#print axioms recovered_13

lemma recovered_14
    (x : Fin (min m n) → ℝ) :
    ‖rectangularDiagonal x‖ =
      ‖(WithLp.toLp (p := (2 : ENNReal)) x : EuclideanSpace ℝ (Fin (min m n)))‖ := by
  first
  | exact _root_.frobenius_norm_rectangularDiagonal_eq_toLp
  | exact _root_.frobenius_norm_rectangularDiagonal_eq_toLp (x := x)
  | solve | apply _root_.frobenius_norm_rectangularDiagonal_eq_toLp <;> assumption
  | solve | symm; apply _root_.frobenius_norm_rectangularDiagonal_eq_toLp <;> assumption

#print axioms recovered_14

private lemma recovered_15
    (x y : Fin (min m n) → ℝ) :
    ‖rectangularDiagonal x - rectangularDiagonal y‖ =
      ‖(WithLp.toLp (p := (2 : ENNReal)) (x - y) :
          EuclideanSpace ℝ (Fin (min m n)))‖ := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap07.Theorem_7_7.0.theorem7_7_frobenius_norm_rectangularDiagonal_sub_eq")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap07.Theorem_7_7.0.theorem7_7_frobenius_norm_rectangularDiagonal_sub_eq") (x := x) (y := y)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap07.Theorem_7_7.0.theorem7_7_frobenius_norm_rectangularDiagonal_sub_eq") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap07.Theorem_7_7.0.theorem7_7_frobenius_norm_rectangularDiagonal_sub_eq") <;> assumption

#print axioms recovered_15

lemma recovered_16
    (f : (Fin (min m n) → ℝ) → EReal)
    (U : Matrix.orthogonalGroup (Fin m) ℝ) (V : Matrix.orthogonalGroup (Fin n) ℝ)
    (d : Fin (min m n) → ℝ) (Z : 𝕄) :
    Z ∈ prox[f ∘ singular_value_function] (orthogonalRectangularDiagonalMap U V d) ↔
      (((U : Mₘ)ᵀ) * Z * (V : Mₙ)) ∈
        prox[f ∘ singular_value_function] (rectangularDiagonal d) := by
  first
  | exact _root_.mem_prox_matrixSpectralLift_orthogonal_rectangular_iff
  | exact _root_.mem_prox_matrixSpectralLift_orthogonal_rectangular_iff (f := f) (U := U) (V := V) (d := d) (Z := Z)
  | solve | apply _root_.mem_prox_matrixSpectralLift_orthogonal_rectangular_iff <;> assumption
  | solve | symm; apply _root_.mem_prox_matrixSpectralLift_orthogonal_rectangular_iff <;> assumption

#print axioms recovered_16

def recovered_17 (i : Fin (min m n)) : Fin m → ℝ :=
  fun j ↦ if j.1 = i.1 then -1 else 1

                                                                                            
                  

example : @recovered_17 = (by first | exact @_root_.row_coordinate_sign_pattern | (apply _root_.row_coordinate_sign_pattern <;> assumption) | (intros; apply _root_.row_coordinate_sign_pattern <;> assumption)) := rfl
#print axioms recovered_17

def recovered_18 (i : Fin (min m n)) : Fin n → ℝ :=
  fun j ↦ if j.1 = i.1 then -1 else 1

                                                                                                 

example : @recovered_18 = (by first | exact @_root_.column_coordinate_sign_pattern | (apply _root_.column_coordinate_sign_pattern <;> assumption) | (intros; apply _root_.column_coordinate_sign_pattern <;> assumption)) := rfl
#print axioms recovered_18

lemma recovered_19
    (i : Fin (min m n)) :
    Matrix.diagonal (row_coordinate_sign_pattern (m := m) (n := n) i) ∈
      Matrix.orthogonalGroup (Fin m) ℝ := by
  first
  | exact _root_.rowCoordinateSignFlip_mem_orthogonalGroup
  | exact _root_.rowCoordinateSignFlip_mem_orthogonalGroup (i := i)
  | solve | apply _root_.rowCoordinateSignFlip_mem_orthogonalGroup <;> assumption
  | solve | symm; apply _root_.rowCoordinateSignFlip_mem_orthogonalGroup <;> assumption

#print axioms recovered_19

noncomputable def recovered_20
    (i : Fin (min m n)) : Matrix.orthogonalGroup (Fin m) ℝ :=
  ⟨Matrix.diagonal (row_coordinate_sign_pattern (m := m) (n := n) i),
    rowCoordinateSignFlip_mem_orthogonalGroup (m := m) (n := n) i⟩

                                                                                         
          

example : @recovered_20 = (by first | exact @_root_.rowCoordinateSignFlip | (apply _root_.rowCoordinateSignFlip <;> assumption) | (intros; apply _root_.rowCoordinateSignFlip <;> assumption)) := rfl
#print axioms recovered_20

lemma recovered_21
    (i : Fin (min m n)) :
    Matrix.diagonal (column_coordinate_sign_pattern (m := m) (n := n) i) ∈
      Matrix.orthogonalGroup (Fin n) ℝ := by
  first
  | exact _root_.columnCoordinateSignFlip_mem_orthogonalGroup
  | exact _root_.columnCoordinateSignFlip_mem_orthogonalGroup (i := i)
  | solve | apply _root_.columnCoordinateSignFlip_mem_orthogonalGroup <;> assumption
  | solve | symm; apply _root_.columnCoordinateSignFlip_mem_orthogonalGroup <;> assumption

#print axioms recovered_21

noncomputable def recovered_22
    (i : Fin (min m n)) : Matrix.orthogonalGroup (Fin n) ℝ :=
  ⟨Matrix.diagonal (column_coordinate_sign_pattern (m := m) (n := n) i),
    columnCoordinateSignFlip_mem_orthogonalGroup (m := m) (n := n) i⟩

                                                                                                
                                          

example : @recovered_22 = (by first | exact @_root_.columnCoordinateSignFlip | (apply _root_.columnCoordinateSignFlip <;> assumption) | (intros; apply _root_.columnCoordinateSignFlip <;> assumption)) := rfl
#print axioms recovered_22

lemma recovered_23
    (i : Fin (min m n)) (W : 𝕄) (j : Fin m) (k : Fin n) :
    (((rowCoordinateSignFlip (m := m) (n := n) i : Mₘ) * W *
      ((columnCoordinateSignFlip (m := m) (n := n) i : Mₙ)ᵀ)) j k) =
      row_coordinate_sign_pattern (m := m) (n := n) i j * W j k *
        column_coordinate_sign_pattern (m := m) (n := n) i k := by
  first
  | exact _root_.pairedCoordinateSignFlip_conjugate_apply
  | exact _root_.pairedCoordinateSignFlip_conjugate_apply (i := i) (W := W) (j := j) (k := k)
  | solve | apply _root_.pairedCoordinateSignFlip_conjugate_apply <;> assumption
  | solve | symm; apply _root_.pairedCoordinateSignFlip_conjugate_apply <;> assumption

#print axioms recovered_23

lemma recovered_24
    (i : Fin (min m n)) (d : Fin (min m n) → ℝ) :
    orthogonalRectangularDiagonalMap
        (rowCoordinateSignFlip (m := m) (n := n) i)
        (columnCoordinateSignFlip (m := m) (n := n) i) d =
      rectangularDiagonal d := by
  first
  | exact _root_.pairedCoordinateSignFlip_fixes_rectangularDiagonal
  | exact _root_.pairedCoordinateSignFlip_fixes_rectangularDiagonal (i := i) (d := d)
  | solve | apply _root_.pairedCoordinateSignFlip_fixes_rectangularDiagonal <;> assumption
  | solve | symm; apply _root_.pairedCoordinateSignFlip_fixes_rectangularDiagonal <;> assumption

#print axioms recovered_24

lemma recovered_25
    (W : 𝕄)
    (hfix : ∀ i : Fin (min m n),
      ((rowCoordinateSignFlip (m := m) (n := n) i : Mₘ) * W *
        ((columnCoordinateSignFlip (m := m) (n := n) i : Mₙ)ᵀ)) = W) :
    ∃ w : Fin (min m n) → ℝ, W = rectangularDiagonal w := by
  first
  | exact _root_.eq_rectangularDiagonal_of_fixed_by_pairedCoordinateSignFlip
  | exact _root_.eq_rectangularDiagonal_of_fixed_by_pairedCoordinateSignFlip (W := W) (hfix := hfix)
  | solve | apply _root_.eq_rectangularDiagonal_of_fixed_by_pairedCoordinateSignFlip <;> assumption
  | solve | symm; apply _root_.eq_rectangularDiagonal_of_fixed_by_pairedCoordinateSignFlip <;> assumption

#print axioms recovered_25

lemma recovered_26
    (f : (Fin (min m n) → ℝ) → EReal)
    (hf_symm : Function.IsAbsolutelyPermutationSymmetric f)
    (hf_closed : LowerSemicontinuous f) (hf_convex : is_convex_function f)
    (d : Fin (min m n) → ℝ) {W : 𝕄}
    (hW : W ∈ prox[f ∘ singular_value_function] (rectangularDiagonal d)) :
    ∃ w : Fin (min m n) → ℝ, W = rectangularDiagonal w := by
  first
  | exact _root_.rectangular_basis_prox_is_rectangularDiagonal
  | exact _root_.rectangular_basis_prox_is_rectangularDiagonal (f := f) (hf_symm := hf_symm) (hf_closed := hf_closed) (hf_convex := hf_convex) (d := d) (W := W) (hW := hW)
  | solve | apply _root_.rectangular_basis_prox_is_rectangularDiagonal <;> assumption
  | solve | symm; apply _root_.rectangular_basis_prox_is_rectangularDiagonal <;> assumption

#print axioms recovered_26

lemma recovered_27
    (f : (Fin (min m n) → ℝ) → EReal)
    (hf_symm : Function.IsAbsolutelyPermutationSymmetric f)
    (d w : Fin (min m n) → ℝ)
    (hdiag :
      rectangularDiagonal w ∈ prox[f ∘ singular_value_function] (rectangularDiagonal d)) :
    WithLp.toLp (p := (2 : ENNReal)) w ∈
      prox[fun y : EuclideanSpace ℝ (Fin (min m n)) ↦ f y.ofLp]
        (WithLp.toLp (p := (2 : ENNReal)) d) := by
  first
  | exact _root_.rectangularDiagonal_mem_prox_euclidean_of_mem_prox_matrixSpectralLift
  | exact _root_.rectangularDiagonal_mem_prox_euclidean_of_mem_prox_matrixSpectralLift (f := f) (hf_symm := hf_symm) (d := d) (w := w) (hdiag := hdiag)
  | solve | apply _root_.rectangularDiagonal_mem_prox_euclidean_of_mem_prox_matrixSpectralLift <;> assumption
  | solve | symm; apply _root_.rectangularDiagonal_mem_prox_euclidean_of_mem_prox_matrixSpectralLift <;> assumption

#print axioms recovered_27

theorem recovered_28
    (f : (Fin (min m n) → ℝ) → EReal) (hf_symm : Function.IsAbsolutelyPermutationSymmetric f)
    (hf_closed : LowerSemicontinuous f) (hf_convex : is_convex_function f)
    (X : 𝕄) (U : Matrix.orthogonalGroup (Fin m) ℝ)
    (V : Matrix.orthogonalGroup (Fin n) ℝ)
    (hsvd : X = orthogonalRectangularDiagonalMap U V (singular_value_function X)) :
    prox[f ∘ singular_value_function] X =
      orthogonalRectangularDiagonalMapEuclidean U V ''
        prox[fun y : EuclideanSpace ℝ (Fin (min m n)) ↦ f y.ofLp]
          (WithLp.toLp (p := (2 : ENNReal)) (singular_value_function X)) := by
  first
  | exact _root_.prox_matrixSpectralLift_eq_image_orthogonalRectangularDiagonalMap
  | exact _root_.prox_matrixSpectralLift_eq_image_orthogonalRectangularDiagonalMap (f := f) (hf_symm := hf_symm) (hf_closed := hf_closed) (hf_convex := hf_convex) (X := X) (U := U) (V := V) (hsvd := hsvd)
  | solve | apply _root_.prox_matrixSpectralLift_eq_image_orthogonalRectangularDiagonalMap <;> assumption
  | solve | symm; apply _root_.prox_matrixSpectralLift_eq_image_orthogonalRectangularDiagonalMap <;> assumption

#print axioms recovered_28

theorem recovered_29
    {f : (Fin (min m n) → ℝ) → EReal} (hf_symm : Function.IsAbsolutelyPermutationSymmetric f)
    (hf_closed : LowerSemicontinuous f) (hf_convex : is_convex_function f)
    {X : 𝕄} {U : Matrix.orthogonalGroup (Fin m) ℝ}
    {V : Matrix.orthogonalGroup (Fin n) ℝ}
    (hsvd : X = orthogonalRectangularDiagonalMap U V (singular_value_function X))
    {x : EuclideanSpace ℝ (Fin (min m n))}
    (hprox : prox[fun y : EuclideanSpace ℝ (Fin (min m n)) ↦ f y.ofLp]
        (WithLp.toLp (p := (2 : ENNReal)) (singular_value_function X)) = {x}) :
    prox[f ∘ singular_value_function] X = {orthogonalRectangularDiagonalMapEuclidean U V x} := by
  first
  | exact _root_.prox_matrixSpectralLift_eq_singleton_orthogonalRectangularDiagonalMap
  | exact _root_.prox_matrixSpectralLift_eq_singleton_orthogonalRectangularDiagonalMap (f := f) (hf_symm := hf_symm) (hf_closed := hf_closed) (hf_convex := hf_convex) (X := X) (U := U) (V := V) (hsvd := hsvd) (x := x) (hprox := hprox)
  | solve | apply _root_.prox_matrixSpectralLift_eq_singleton_orthogonalRectangularDiagonalMap <;> assumption
  | solve | symm; apply _root_.prox_matrixSpectralLift_eq_singleton_orthogonalRectangularDiagonalMap <;> assumption

#print axioms recovered_29
end


end


end Recovery_F_da43f68ab94698fae3c402aa
