import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap06.Definition_6_8
import ReasLib.Analysis.Optimization.Huber
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_347eff1d2a4baed525dd469d




                                                                               

universe u

noncomputable section

section

variable {E : Type u} [NormedAddCommGroup E]

                                                                                                
                                                                                               
                                                                                                
                                                                                              
                                                                                                 
                                                      

                                                                                            
                                                                                    
                                   

def recovered_0 (μ : PosReal) : E → ℝ :=
  fun x ↦ if ‖x‖ ≤ μ then (1 / (2 * μ)) * ‖x‖ ^ (2 : ℕ) else ‖x‖ - μ / 2


                                                                                                 
              
                                                                                        

example : @recovered_0 = @_root_.huber_function := rfl
#print axioms recovered_0

@[simp] theorem recovered_1 (μ : PosReal) (x : E) :
    H[μ] x =
      if ‖x‖ ≤ μ then (1 / (2 * μ)) * ‖x‖ ^ (2 : ℕ) else ‖x‖ - μ / 2 := by
  first
  | exact _root_.huber_function_apply
  | exact _root_.huber_function_apply (μ := μ) (x := x)
  | solve | apply _root_.huber_function_apply <;> assumption

#print axioms recovered_1

@[simp] theorem recovered_2 (μ : PosReal) :
    (H[μ] : E → ℝ) =
      fun x ↦ if ‖x‖ ≤ μ then (1 / (2 * μ)) * ‖x‖ ^ (2 : ℕ) else ‖x‖ - μ / 2 := by
  first
  | exact _root_.huber_function_def
  | exact _root_.huber_function_def (μ := μ)
  | solve | apply _root_.huber_function_def <;> assumption

#print axioms recovered_2

theorem recovered_3 (μ : PosReal) {x : E} (hx : ‖x‖ ≤ μ) :
    H[μ] x = (1 / (2 * μ)) * ‖x‖ ^ (2 : ℕ) := by
  first
  | exact _root_.huber_function_of_norm_le
  | exact _root_.huber_function_of_norm_le (μ := μ) (x := x) (hx := hx)
  | solve | apply _root_.huber_function_of_norm_le <;> assumption

#print axioms recovered_3

theorem recovered_4 (μ : PosReal) {x : E} (hx : μ < ‖x‖) :
    H[μ] x = ‖x‖ - μ / 2 := by
  first
  | exact _root_.huber_function_of_mu_lt_norm
  | exact _root_.huber_function_of_mu_lt_norm (μ := μ) (x := x) (hx := hx)
  | solve | apply _root_.huber_function_of_mu_lt_norm <;> assumption

#print axioms recovered_4
end


end


end Recovery_F_347eff1d2a4baed525dd469d
