import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap12.Definition_12_13
import ReasLib.Analysis.Matrix.TotalVariation
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_4a547b0da3e4df9afc46b377

open Lean Elab Term in
elab "recoveryPrivate% " key:str : term => do
  let env ← getEnv
  let requested := key.getString
  let some (name, _) := env.constants.toList.find? (fun (name, _) => name.toString == requested)
    | throwError "Private proof was not found"
  Lean.Meta.mkConstWithFreshMVarLevels name



                                                                               

open scoped BigOperators

noncomputable section

section

open Matrix

variable {rows cols : ℕ}

local notation "Mmn" => Matrix (Fin rows) (Fin cols) ℝ
local notation "PixelIndex" => Fin rows × Fin cols

                                                                                          
                                                                     

                                                                                                  
                                                                                                   
                                                                                              
                                                                                         
                               


private def recovered_0
    (x : Mmn) (i : Fin rows) (j : Fin cols) : ℝ :=
  if h : j.1 + 1 < cols then x i ⟨j.1 + 1, h⟩ else x i j


example : @recovered_0 = (by first | exact @_root_.rightBoundaryExtension | (apply _root_.rightBoundaryExtension <;> assumption) | (intros; apply _root_.rightBoundaryExtension <;> assumption)) := rfl
#print axioms recovered_0

private def recovered_1
    (x : Mmn) (i : Fin rows) (j : Fin cols) : ℝ :=
  if h : i.1 + 1 < rows then x ⟨i.1 + 1, h⟩ j else x i j

                                                                                                
                   

example : @recovered_1 = (by first | exact @_root_.downBoundaryExtension | (apply _root_.downBoundaryExtension <;> assumption) | (intros; apply _root_.downBoundaryExtension <;> assumption)) := rfl
#print axioms recovered_1

@[simp] private theorem recovered_2
    (x : Matrix (Fin rows) (Fin (cols + 1)) ℝ) (i : Fin rows) (j : Fin cols) :
    rightBoundaryExtension x i (Fin.castSucc j) = x i j.succ := by
  first
  | exact _root_.rightBoundaryExtension_castSucc
  | exact _root_.rightBoundaryExtension_castSucc (x := x) (i := i) (j := j)
  | solve | apply _root_.rightBoundaryExtension_castSucc <;> assumption
  | solve | symm; apply _root_.rightBoundaryExtension_castSucc <;> assumption

#print axioms recovered_2

@[simp] private theorem recovered_3
    (x : Matrix (Fin rows) (Fin (cols + 1)) ℝ) (i : Fin rows) :
    rightBoundaryExtension x i (Fin.last cols) = x i (Fin.last cols) := by
  first
  | exact _root_.rightBoundaryExtension_last
  | exact _root_.rightBoundaryExtension_last (x := x) (i := i)
  | solve | apply _root_.rightBoundaryExtension_last <;> assumption
  | solve | symm; apply _root_.rightBoundaryExtension_last <;> assumption

#print axioms recovered_3

@[simp] private theorem recovered_4
    (x : Matrix (Fin (rows + 1)) (Fin cols) ℝ) (i : Fin rows) (j : Fin cols) :
    downBoundaryExtension x (Fin.castSucc i) j = x i.succ j := by
  first
  | exact _root_.downBoundaryExtension_castSucc
  | exact _root_.downBoundaryExtension_castSucc (x := x) (i := i) (j := j)
  | solve | apply _root_.downBoundaryExtension_castSucc <;> assumption
  | solve | symm; apply _root_.downBoundaryExtension_castSucc <;> assumption

#print axioms recovered_4

@[simp] private theorem recovered_5
    (x : Matrix (Fin (rows + 1)) (Fin cols) ℝ) (j : Fin cols) :
    downBoundaryExtension x (Fin.last rows) j = x (Fin.last rows) j := by
  first
  | exact _root_.downBoundaryExtension_last
  | exact _root_.downBoundaryExtension_last (x := x) (j := j)
  | solve | apply _root_.downBoundaryExtension_last <;> assumption
  | solve | symm; apply _root_.downBoundaryExtension_last <;> assumption

#print axioms recovered_5

def recovered_6
    (x : Mmn) (ij : PixelIndex) : ℝ :=
  let i := ij.1
  let j := ij.2
  let xij := x i j
  let right := rightBoundaryExtension x i j
  let down := downBoundaryExtension x i j
  Real.sqrt ((xij - right) ^ (2 : ℕ) + (xij - down) ^ (2 : ℕ))

                                          
                                                                                            
                                       

example : @recovered_6 = (by first | exact @_root_.isotropic_two_dimensional_total_variation_site_term | (apply _root_.isotropic_two_dimensional_total_variation_site_term <;> assumption) | (intros; apply _root_.isotropic_two_dimensional_total_variation_site_term <;> assumption)) := rfl
#print axioms recovered_6

def recovered_7
    (x : Mmn) (ij : PixelIndex) : ℝ :=
  let i := ij.1
  let j := ij.2
  let xij := x i j
  let right := rightBoundaryExtension x i j
  let down := downBoundaryExtension x i j
  |xij - right| + |xij - down|

                                                                                              
                                                           

example : @recovered_7 = (by first | exact @_root_.anisotropic_two_dimensional_total_variation_site_term | (apply _root_.anisotropic_two_dimensional_total_variation_site_term <;> assumption) | (intros; apply _root_.anisotropic_two_dimensional_total_variation_site_term <;> assumption)) := rfl
#print axioms recovered_7

@[simp] private theorem recovered_8
    (x : Matrix (Fin (rows + 1)) (Fin (cols + 1)) ℝ) (i : Fin rows) (j : Fin cols) :
    isotropic_two_dimensional_total_variation_site_term x (Fin.castSucc i, Fin.castSucc j) =
      Real.sqrt ((x (Fin.castSucc i) (Fin.castSucc j) - x (Fin.castSucc i) j.succ) ^ (2 : ℕ) +
        (x (Fin.castSucc i) (Fin.castSucc j) - x i.succ (Fin.castSucc j)) ^ (2 : ℕ)) := by
  first
  | exact _root_.isotropic_site_term_castSucc_castSucc
  | exact _root_.isotropic_site_term_castSucc_castSucc (x := x) (i := i) (j := j)
  | solve | apply _root_.isotropic_site_term_castSucc_castSucc <;> assumption
  | solve | symm; apply _root_.isotropic_site_term_castSucc_castSucc <;> assumption

#print axioms recovered_8

@[simp] private theorem recovered_9
    (x : Matrix (Fin (rows + 1)) (Fin (cols + 1)) ℝ) (j : Fin cols) :
    isotropic_two_dimensional_total_variation_site_term x (Fin.last rows, Fin.castSucc j) =
      |x (Fin.last rows) (Fin.castSucc j) - x (Fin.last rows) j.succ| := by
  first
  | exact _root_.isotropic_site_term_last_row
  | exact _root_.isotropic_site_term_last_row (x := x) (j := j)
  | solve | apply _root_.isotropic_site_term_last_row <;> assumption
  | solve | symm; apply _root_.isotropic_site_term_last_row <;> assumption

#print axioms recovered_9

@[simp] private theorem recovered_10
    (x : Matrix (Fin (rows + 1)) (Fin (cols + 1)) ℝ) (i : Fin rows) :
    isotropic_two_dimensional_total_variation_site_term x (Fin.castSucc i, Fin.last cols) =
      |x (Fin.castSucc i) (Fin.last cols) - x i.succ (Fin.last cols)| := by
  first
  | exact _root_.isotropic_site_term_last_col
  | exact _root_.isotropic_site_term_last_col (x := x) (i := i)
  | solve | apply _root_.isotropic_site_term_last_col <;> assumption
  | solve | symm; apply _root_.isotropic_site_term_last_col <;> assumption

#print axioms recovered_10

@[simp] private theorem recovered_11
    (x : Matrix (Fin (rows + 1)) (Fin (cols + 1)) ℝ) :
    isotropic_two_dimensional_total_variation_site_term x (Fin.last rows, Fin.last cols) = 0 := by
  first
  | exact _root_.isotropic_site_term_last_last
  | exact _root_.isotropic_site_term_last_last (x := x)
  | solve | apply _root_.isotropic_site_term_last_last <;> assumption
  | solve | symm; apply _root_.isotropic_site_term_last_last <;> assumption

#print axioms recovered_11

@[simp] private theorem recovered_12
    (x : Matrix (Fin (rows + 1)) (Fin (cols + 1)) ℝ) (i : Fin rows) (j : Fin cols) :
    anisotropic_two_dimensional_total_variation_site_term x (Fin.castSucc i, Fin.castSucc j) =
      (|x (Fin.castSucc i) (Fin.castSucc j) - x (Fin.castSucc i) j.succ| +
        |x (Fin.castSucc i) (Fin.castSucc j) - x i.succ (Fin.castSucc j)|) := by
  first
  | exact _root_.anisotropic_site_term_castSucc_castSucc
  | exact _root_.anisotropic_site_term_castSucc_castSucc (x := x) (i := i) (j := j)
  | solve | apply _root_.anisotropic_site_term_castSucc_castSucc <;> assumption
  | solve | symm; apply _root_.anisotropic_site_term_castSucc_castSucc <;> assumption

#print axioms recovered_12

@[simp] private theorem recovered_13
    (x : Matrix (Fin (rows + 1)) (Fin (cols + 1)) ℝ) (j : Fin cols) :
    anisotropic_two_dimensional_total_variation_site_term x (Fin.last rows, Fin.castSucc j) =
      |x (Fin.last rows) (Fin.castSucc j) - x (Fin.last rows) j.succ| := by
  first
  | exact _root_.anisotropic_site_term_last_row
  | exact _root_.anisotropic_site_term_last_row (x := x) (j := j)
  | solve | apply _root_.anisotropic_site_term_last_row <;> assumption
  | solve | symm; apply _root_.anisotropic_site_term_last_row <;> assumption

#print axioms recovered_13

@[simp] private theorem recovered_14
    (x : Matrix (Fin (rows + 1)) (Fin (cols + 1)) ℝ) (i : Fin rows) :
    anisotropic_two_dimensional_total_variation_site_term x (Fin.castSucc i, Fin.last cols) =
      |x (Fin.castSucc i) (Fin.last cols) - x i.succ (Fin.last cols)| := by
  first
  | exact _root_.anisotropic_site_term_last_col
  | exact _root_.anisotropic_site_term_last_col (x := x) (i := i)
  | solve | apply _root_.anisotropic_site_term_last_col <;> assumption
  | solve | symm; apply _root_.anisotropic_site_term_last_col <;> assumption

#print axioms recovered_14

@[simp] private theorem recovered_15
    (x : Matrix (Fin (rows + 1)) (Fin (cols + 1)) ℝ) :
    anisotropic_two_dimensional_total_variation_site_term x (Fin.last rows, Fin.last cols) = 0 := by
  first
  | exact _root_.anisotropic_site_term_last_last
  | exact _root_.anisotropic_site_term_last_last (x := x)
  | solve | apply _root_.anisotropic_site_term_last_last <;> assumption
  | solve | symm; apply _root_.anisotropic_site_term_last_last <;> assumption

#print axioms recovered_15

def recovered_16 (x : Mmn) : ℝ :=
  ∑ ij : PixelIndex, isotropic_two_dimensional_total_variation_site_term x ij


example : @recovered_16 = (by first | exact @_root_.isotropic_two_dimensional_total_variation | (apply _root_.isotropic_two_dimensional_total_variation <;> assumption) | (intros; apply _root_.isotropic_two_dimensional_total_variation <;> assumption)) := rfl
#print axioms recovered_16

                                                                                                
                                                                                           

@[simp] theorem recovered_17
    (x : Mmn) :
    TV_I x =
      ∑ ij : PixelIndex, isotropic_two_dimensional_total_variation_site_term x ij := by
  first
  | exact _root_.isotropic_two_dimensional_total_variation_apply
  | exact _root_.isotropic_two_dimensional_total_variation_apply (x := x)
  | solve | apply _root_.isotropic_two_dimensional_total_variation_apply <;> assumption
  | solve | symm; apply _root_.isotropic_two_dimensional_total_variation_apply <;> assumption

#print axioms recovered_17

@[simp] theorem recovered_18
    (x : Matrix (Fin 0) (Fin cols) ℝ) :
    TV_I x = 0 := by
  first
  | exact _root_.isotropic_two_dimensional_total_variation_zero_rows
  | exact _root_.isotropic_two_dimensional_total_variation_zero_rows (x := x)
  | solve | apply _root_.isotropic_two_dimensional_total_variation_zero_rows <;> assumption
  | solve | symm; apply _root_.isotropic_two_dimensional_total_variation_zero_rows <;> assumption

#print axioms recovered_18

@[simp] theorem recovered_19
    (x : Matrix (Fin rows) (Fin 0) ℝ) :
    TV_I x = 0 := by
  first
  | exact _root_.isotropic_two_dimensional_total_variation_zero_cols
  | exact _root_.isotropic_two_dimensional_total_variation_zero_cols (x := x)
  | solve | apply _root_.isotropic_two_dimensional_total_variation_zero_cols <;> assumption
  | solve | symm; apply _root_.isotropic_two_dimensional_total_variation_zero_cols <;> assumption

#print axioms recovered_19

private theorem recovered_20
    (x : Matrix (Fin (rows + 1)) (Fin (cols + 1)) ℝ) :
    (∑ ij : Fin (rows + 1) × Fin (cols + 1),
        isotropic_two_dimensional_total_variation_site_term x ij) =
      ∑ i : Fin rows, ∑ j : Fin cols,
        Real.sqrt ((x (Fin.castSucc i) (Fin.castSucc j) - x (Fin.castSucc i) j.succ) ^ (2 : ℕ) +
          (x (Fin.castSucc i) (Fin.castSucc j) - x i.succ (Fin.castSucc j)) ^ (2 : ℕ)) +
      ∑ j : Fin cols, |x (Fin.last rows) (Fin.castSucc j) - x (Fin.last rows) j.succ| +
      ∑ i : Fin rows, |x (Fin.castSucc i) (Fin.last cols) - x i.succ (Fin.last cols)| := by
  first
  | exact (recoveryPrivate% "_private.ReasLib.Analysis.Matrix.TotalVariation.0.isotropic_two_dimensional_total_variation_site_sum_nonempty_expansion")
  | exact (recoveryPrivate% "_private.ReasLib.Analysis.Matrix.TotalVariation.0.isotropic_two_dimensional_total_variation_site_sum_nonempty_expansion") (x := x)
  | solve | apply (recoveryPrivate% "_private.ReasLib.Analysis.Matrix.TotalVariation.0.isotropic_two_dimensional_total_variation_site_sum_nonempty_expansion") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.ReasLib.Analysis.Matrix.TotalVariation.0.isotropic_two_dimensional_total_variation_site_sum_nonempty_expansion") <;> assumption

#print axioms recovered_20

theorem recovered_21
    (x : Mmn) :
    TV_I x =
      ∑ ij : Fin rows × Fin cols, isotropic_two_dimensional_total_variation_site_term x ij := by
  first
  | exact _root_.isotropic_two_dimensional_total_variation_apply
  | exact _root_.isotropic_two_dimensional_total_variation_apply (x := x)
  | solve | apply _root_.isotropic_two_dimensional_total_variation_apply <;> assumption
  | solve | symm; apply _root_.isotropic_two_dimensional_total_variation_apply <;> assumption

#print axioms recovered_21

theorem recovered_22
    (x : Matrix (Fin (rows + 1)) (Fin (cols + 1)) ℝ) :
    TV_I x =
      ∑ i : Fin rows, ∑ j : Fin cols,
        Real.sqrt ((x (Fin.castSucc i) (Fin.castSucc j) - x (Fin.castSucc i) j.succ) ^ (2 : ℕ) +
          (x (Fin.castSucc i) (Fin.castSucc j) - x i.succ (Fin.castSucc j)) ^ (2 : ℕ)) +
      ∑ j : Fin cols, |x (Fin.last rows) (Fin.castSucc j) - x (Fin.last rows) j.succ| +
      ∑ i : Fin rows, |x (Fin.castSucc i) (Fin.last cols) - x i.succ (Fin.last cols)| := by
  first
  | exact _root_.isotropic_two_dimensional_total_variation_formula
  | exact _root_.isotropic_two_dimensional_total_variation_formula (x := x)
  | solve | apply _root_.isotropic_two_dimensional_total_variation_formula <;> assumption
  | solve | symm; apply _root_.isotropic_two_dimensional_total_variation_formula <;> assumption

#print axioms recovered_22

def recovered_23 (x : Mmn) : ℝ :=
  ∑ ij : PixelIndex, anisotropic_two_dimensional_total_variation_site_term x ij


example : @recovered_23 = (by first | exact @_root_.anisotropic_two_dimensional_total_variation | (apply _root_.anisotropic_two_dimensional_total_variation <;> assumption) | (intros; apply _root_.anisotropic_two_dimensional_total_variation <;> assumption)) := rfl
#print axioms recovered_23

                                                                                            
         
                                                                                              

@[simp] theorem recovered_24
    (x : Mmn) :
    TV_l1 x =
      ∑ ij : PixelIndex, anisotropic_two_dimensional_total_variation_site_term x ij := by
  first
  | exact _root_.anisotropic_two_dimensional_total_variation_apply
  | exact _root_.anisotropic_two_dimensional_total_variation_apply (x := x)
  | solve | apply _root_.anisotropic_two_dimensional_total_variation_apply <;> assumption
  | solve | symm; apply _root_.anisotropic_two_dimensional_total_variation_apply <;> assumption

#print axioms recovered_24

@[simp] theorem recovered_25
    (x : Matrix (Fin 0) (Fin cols) ℝ) :
    TV_l1 x = 0 := by
  first
  | exact _root_.anisotropic_two_dimensional_total_variation_zero_rows
  | exact _root_.anisotropic_two_dimensional_total_variation_zero_rows (x := x)
  | solve | apply _root_.anisotropic_two_dimensional_total_variation_zero_rows <;> assumption
  | solve | symm; apply _root_.anisotropic_two_dimensional_total_variation_zero_rows <;> assumption

#print axioms recovered_25

@[simp] theorem recovered_26
    (x : Matrix (Fin rows) (Fin 0) ℝ) :
    TV_l1 x = 0 := by
  first
  | exact _root_.anisotropic_two_dimensional_total_variation_zero_cols
  | exact _root_.anisotropic_two_dimensional_total_variation_zero_cols (x := x)
  | solve | apply _root_.anisotropic_two_dimensional_total_variation_zero_cols <;> assumption
  | solve | symm; apply _root_.anisotropic_two_dimensional_total_variation_zero_cols <;> assumption

#print axioms recovered_26

private theorem recovered_27
    (x : Matrix (Fin (rows + 1)) (Fin (cols + 1)) ℝ) :
    (∑ ij : Fin (rows + 1) × Fin (cols + 1),
        anisotropic_two_dimensional_total_variation_site_term x ij) =
      ∑ i : Fin rows, ∑ j : Fin cols,
        (|x (Fin.castSucc i) (Fin.castSucc j) - x (Fin.castSucc i) j.succ| +
          |x (Fin.castSucc i) (Fin.castSucc j) - x i.succ (Fin.castSucc j)|) +
      ∑ j : Fin cols, |x (Fin.last rows) (Fin.castSucc j) - x (Fin.last rows) j.succ| +
      ∑ i : Fin rows, |x (Fin.castSucc i) (Fin.last cols) - x i.succ (Fin.last cols)| := by
  first
  | exact (recoveryPrivate% "_private.ReasLib.Analysis.Matrix.TotalVariation.0.anisotropic_two_dimensional_total_variation_site_sum_nonempty_expansion")
  | exact (recoveryPrivate% "_private.ReasLib.Analysis.Matrix.TotalVariation.0.anisotropic_two_dimensional_total_variation_site_sum_nonempty_expansion") (x := x)
  | solve | apply (recoveryPrivate% "_private.ReasLib.Analysis.Matrix.TotalVariation.0.anisotropic_two_dimensional_total_variation_site_sum_nonempty_expansion") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.ReasLib.Analysis.Matrix.TotalVariation.0.anisotropic_two_dimensional_total_variation_site_sum_nonempty_expansion") <;> assumption

#print axioms recovered_27

theorem recovered_28
    (x : Mmn) :
    TV_l1 x =
      ∑ ij : Fin rows × Fin cols,
        anisotropic_two_dimensional_total_variation_site_term x ij := by
  first
  | exact _root_.anisotropic_two_dimensional_total_variation_apply
  | exact _root_.anisotropic_two_dimensional_total_variation_apply (x := x)
  | solve | apply _root_.anisotropic_two_dimensional_total_variation_apply <;> assumption
  | solve | symm; apply _root_.anisotropic_two_dimensional_total_variation_apply <;> assumption

#print axioms recovered_28

theorem recovered_29
    (x : Matrix (Fin (rows + 1)) (Fin (cols + 1)) ℝ) :
    TV_l1 x =
      ∑ i : Fin rows, ∑ j : Fin cols,
        (|x (Fin.castSucc i) (Fin.castSucc j) - x (Fin.castSucc i) j.succ| +
          |x (Fin.castSucc i) (Fin.castSucc j) - x i.succ (Fin.castSucc j)|) +
      ∑ j : Fin cols, |x (Fin.last rows) (Fin.castSucc j) - x (Fin.last rows) j.succ| +
      ∑ i : Fin rows, |x (Fin.castSucc i) (Fin.last cols) - x i.succ (Fin.last cols)| := by
  first
  | exact _root_.anisotropic_two_dimensional_total_variation_formula
  | exact _root_.anisotropic_two_dimensional_total_variation_formula (x := x)
  | solve | apply _root_.anisotropic_two_dimensional_total_variation_formula <;> assumption
  | solve | symm; apply _root_.anisotropic_two_dimensional_total_variation_formula <;> assumption

#print axioms recovered_29
end


end


end Recovery_F_4a547b0da3e4df9afc46b377
