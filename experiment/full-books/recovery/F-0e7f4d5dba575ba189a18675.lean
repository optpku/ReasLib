import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap10.Lemma_10_61
import FirstOrderMethodsOptimization_Beck_2017.Chap01.Lemma_1_1
import ReasLib.Analysis.Normed.StrongDual
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_0e7f4d5dba575ba189a18675




                                                                               

noncomputable section

universe u

open Metric

section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

                                                                                             
                                                                                           
                                                                                  

def recovered_0 (a : E →L[ℝ] ℝ) : Set E :=
  { x : E | ‖x‖ ≤ 1 ∧ a x = ‖a‖ }


example : @recovered_0 = (by first | exact @_root_.primalCounterparts | (apply _root_.primalCounterparts <;> assumption) | (intros; apply _root_.primalCounterparts <;> assumption)) := rfl
#print axioms recovered_0
end

                                                                                              
                                                                                      
local notation "Λ[" a "]" => primalCounterparts a

section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

                                                                                                
                                                                              

lemma recovered_1
    {a : E →L[ℝ] ℝ} {x0 x : E}
    (_hx0 : x0 ∈ closedBall (0 : E) 1)
    (hmax : IsMaxOn a (closedBall (0 : E) 1) x0)
    (hx : x ∈ closedBall (0 : E) 1) :
    ‖a x‖ ≤ a x0 := by
  first
  | exact _root_.norm_apply_le_of_isMaxOn_closedBall
  | exact _root_.norm_apply_le_of_isMaxOn_closedBall (a := a) (x0 := x0) (x := x) (_hx0 := _hx0) (hmax := hmax) (hx := hx)
  | solve | apply _root_.norm_apply_le_of_isMaxOn_closedBall <;> assumption
  | solve | symm; apply _root_.norm_apply_le_of_isMaxOn_closedBall <;> assumption

#print axioms recovered_1

lemma recovered_2
    {a : E →L[ℝ] ℝ} {x0 : E}
    (hx0 : x0 ∈ closedBall (0 : E) 1)
    (hmax : IsMaxOn a (closedBall (0 : E) 1) x0) :
    ‖a‖ ≤ a x0 := by
  first
  | exact _root_.norm_le_apply_of_isMaxOn_closedBall
  | exact _root_.norm_le_apply_of_isMaxOn_closedBall (a := a) (x0 := x0) (hx0 := hx0) (hmax := hmax)
  | solve | apply _root_.norm_le_apply_of_isMaxOn_closedBall <;> assumption
  | solve | symm; apply _root_.norm_le_apply_of_isMaxOn_closedBall <;> assumption

#print axioms recovered_2

theorem recovered_3
    {a : E →L[ℝ] ℝ} {aDagger : E} :
    aDagger ∈ Λ[a] ↔
      aDagger ∈ closedBall (0 : E) 1 ∧ IsMaxOn a (closedBall (0 : E) 1) aDagger := by
  first
  | exact _root_.mem_Λ_iff
  | exact _root_.mem_Λ_iff (a := a) (aDagger := aDagger)
  | solve | apply _root_.mem_Λ_iff <;> assumption
  | solve | symm; apply _root_.mem_Λ_iff <;> assumption

#print axioms recovered_3

theorem recovered_4
    {a : E →L[ℝ] ℝ} (ha : a ≠ 0) {aDagger : E}
    (haDagger : aDagger ∈ Λ[a]) :
    ‖aDagger‖ = 1 := by
  first
  | exact _root_.norm_eq_one_of_mem_primalCounterparts
  | exact _root_.norm_eq_one_of_mem_primalCounterparts (a := a) (ha := ha) (aDagger := aDagger) (haDagger := haDagger)
  | solve | apply _root_.norm_eq_one_of_mem_primalCounterparts <;> assumption
  | solve | symm; apply _root_.norm_eq_one_of_mem_primalCounterparts <;> assumption

#print axioms recovered_4

theorem recovered_5
    {a : E →L[ℝ] ℝ} (ha : a = 0) :
    Λ[a] = closedBall (0 : E) 1 := by
  first
  | exact _root_.primalCounterparts_eq_closedBall_of_eq_zero
  | exact _root_.primalCounterparts_eq_closedBall_of_eq_zero (a := a) (ha := ha)
  | solve | apply _root_.primalCounterparts_eq_closedBall_of_eq_zero <;> assumption
  | solve | symm; apply _root_.primalCounterparts_eq_closedBall_of_eq_zero <;> assumption

#print axioms recovered_5

theorem recovered_6
    {a : E →L[ℝ] ℝ} {aDagger : E}
    (haDagger : aDagger ∈ Λ[a]) :
    a aDagger = ‖a‖ := by
  first
  | exact _root_.apply_eq_norm_of_mem_primalCounterparts
  | exact _root_.apply_eq_norm_of_mem_primalCounterparts (a := a) (aDagger := aDagger) (haDagger := haDagger)
  | solve | apply _root_.apply_eq_norm_of_mem_primalCounterparts <;> assumption
  | solve | symm; apply _root_.apply_eq_norm_of_mem_primalCounterparts <;> assumption

#print axioms recovered_6
end


end


end Recovery_F_0e7f4d5dba575ba189a18675
