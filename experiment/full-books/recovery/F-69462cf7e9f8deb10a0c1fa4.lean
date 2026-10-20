import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap06.Definition_6_11
import ReasLib.Analysis.Convex.QuadraticOverLinear
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_69462cf7e9f8deb10a0c1fa4



                                                                               

noncomputable section

                                                                                         
                                                          

                                                                                           
                                                                                             
                                                                                              
                                                                              
                                                                                               
                                                                            

                                                                                             
                                                                                             
                                                                                            
                                    

                                                                                               
                                                                                           

def recovered_0 : ℝ × ℝ → EReal :=
  fun p ↦
    if 0 < p.2 then
      ((p.1 ^ (2 : ℕ) / p.2 : ℝ) : EReal)
    else if p.1 = 0 ∧ p.2 = 0 then
      0
    else
      ⊤


                                                                                               
                                                        
                                                                       

example : @recovered_0 = (by first | exact @_root_.quadratic_over_linear | (apply _root_.quadratic_over_linear <;> assumption) | (intros; apply _root_.quadratic_over_linear <;> assumption)) := rfl
#print axioms recovered_0

@[simp] theorem recovered_1 (s t : ℝ) :
    φ (s, t) =
      if 0 < t then
        ((s ^ (2 : ℕ) / t : ℝ) : EReal)
      else if s = 0 ∧ t = 0 then
        0
      else
        ⊤ := by
  first
  | exact _root_.quadratic_over_linear_apply
  | exact _root_.quadratic_over_linear_apply (s := s) (t := t)
  | solve | apply _root_.quadratic_over_linear_apply <;> assumption
  | solve | symm; apply _root_.quadratic_over_linear_apply <;> assumption

#print axioms recovered_1

@[simp] theorem recovered_2 :
    (φ : ℝ × ℝ → EReal) =
      fun p ↦
        if 0 < p.2 then
          ((p.1 ^ (2 : ℕ) / p.2 : ℝ) : EReal)
        else if p.1 = 0 ∧ p.2 = 0 then
          0
        else
          ⊤ := by
  first
  | exact _root_.quadratic_over_linear_def
  | solve | apply _root_.quadratic_over_linear_def <;> assumption
  | solve | symm; apply _root_.quadratic_over_linear_def <;> assumption

#print axioms recovered_2

theorem recovered_3 {s t : ℝ} (ht : 0 < t) :
    φ (s, t) = ((s ^ (2 : ℕ) / t : ℝ) : EReal) := by
  first
  | exact _root_.quadratic_over_linear_of_pos
  | exact _root_.quadratic_over_linear_of_pos (s := s) (t := t) (ht := ht)
  | solve | apply _root_.quadratic_over_linear_of_pos <;> assumption
  | solve | symm; apply _root_.quadratic_over_linear_of_pos <;> assumption

#print axioms recovered_3

@[simp] theorem recovered_4 :
    φ (0, 0) = 0 := by
  first
  | exact _root_.quadratic_over_linear_zero_zero
  | solve | apply _root_.quadratic_over_linear_zero_zero <;> assumption
  | solve | symm; apply _root_.quadratic_over_linear_zero_zero <;> assumption

#print axioms recovered_4

theorem recovered_5 {s t : ℝ} (ht : t ≤ 0)
    (hst : (s, t) ≠ (0, 0)) :
    φ (s, t) = ⊤ := by
  first
  | exact _root_.quadratic_over_linear_of_nonpos_of_ne_origin
  | exact _root_.quadratic_over_linear_of_nonpos_of_ne_origin (s := s) (t := t) (ht := ht) (hst := hst)
  | solve | apply _root_.quadratic_over_linear_of_nonpos_of_ne_origin <;> assumption
  | solve | symm; apply _root_.quadratic_over_linear_of_nonpos_of_ne_origin <;> assumption

#print axioms recovered_5


end


end Recovery_F_69462cf7e9f8deb10a0c1fa4
