import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap09.MirrorDescentStepsize
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import ReasLib.Analysis.Optimization.MirrorDescentStepsize
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_856d7d074387c7cee9ad6a57




noncomputable section

universe u

                                                                                             
                                                                                               
                                                                                                  
                                                                   

section

                                                             
                                  

def recovered_0 (Lf σ : ℝ) : ℕ → ℝ :=
  fun k ↦ Real.sqrt (2 * σ) / (Lf * Real.sqrt ((k : ℝ) + 1))

                                                                                             
                                        

example : @recovered_0 = (by first | exact @_root_.mirror_descent_predefined_diminishing_stepsize | (apply _root_.mirror_descent_predefined_diminishing_stepsize <;> assumption) | (intros; apply _root_.mirror_descent_predefined_diminishing_stepsize <;> assumption)) := rfl
#print axioms recovered_0

@[simp] theorem recovered_1 (Lf σ : ℝ) (k : ℕ) :
    mirror_descent_predefined_diminishing_stepsize Lf σ k =
      Real.sqrt (2 * σ) / (Lf * Real.sqrt ((k : ℝ) + 1)) := by
  first
  | exact _root_.mirror_descent_predefined_diminishing_stepsize_apply
  | exact _root_.mirror_descent_predefined_diminishing_stepsize_apply (Lf := Lf) (σ := σ) (k := k)
  | solve | apply _root_.mirror_descent_predefined_diminishing_stepsize_apply <;> assumption
  | solve | symm; apply _root_.mirror_descent_predefined_diminishing_stepsize_apply <;> assumption

#print axioms recovered_1
end

section

variable {E : Type u} [NormedAddCommGroup E]

                                                                                             
                                                                                           

def recovered_2 (Lf σ : ℝ) (g : ℕ → E) : ℕ → ℝ :=
  fun k ↦
    if _ : ‖g k‖ = 0 then
      Real.sqrt (2 * σ) / (Lf * Real.sqrt ((k : ℝ) + 1))
    else
      Real.sqrt (2 * σ) / (‖g k‖ * Real.sqrt ((k : ℝ) + 1))

                                                                                                  
                                             

example : @recovered_2 = (by first | exact @_root_.mirror_descent_adaptive_stepsize | (apply _root_.mirror_descent_adaptive_stepsize <;> assumption) | (intros; apply _root_.mirror_descent_adaptive_stepsize <;> assumption)) := rfl
#print axioms recovered_2

@[simp] theorem recovered_3
    (Lf σ : ℝ) (g : ℕ → E) {k : ℕ} (hg : g k = 0) :
    mirror_descent_adaptive_stepsize Lf σ g k =
      Real.sqrt (2 * σ) / (Lf * Real.sqrt ((k : ℝ) + 1)) := by
  first
  | exact _root_.mirror_descent_adaptive_stepsize_apply_zero
  | exact _root_.mirror_descent_adaptive_stepsize_apply_zero (Lf := Lf) (σ := σ) (g := g) (k := k) (hg := hg)
  | solve | apply _root_.mirror_descent_adaptive_stepsize_apply_zero <;> assumption
  | solve | symm; apply _root_.mirror_descent_adaptive_stepsize_apply_zero <;> assumption

#print axioms recovered_3

@[simp] theorem recovered_4
    (Lf σ : ℝ) (g : ℕ → E) {k : ℕ} (hg : g k ≠ 0) :
    mirror_descent_adaptive_stepsize Lf σ g k =
      Real.sqrt (2 * σ) / (‖g k‖ * Real.sqrt ((k : ℝ) + 1)) := by
  first
  | exact _root_.mirror_descent_adaptive_stepsize_apply_nonzero
  | exact _root_.mirror_descent_adaptive_stepsize_apply_nonzero (Lf := Lf) (σ := σ) (g := g) (k := k) (hg := hg)
  | solve | apply _root_.mirror_descent_adaptive_stepsize_apply_nonzero <;> assumption
  | solve | symm; apply _root_.mirror_descent_adaptive_stepsize_apply_nonzero <;> assumption

#print axioms recovered_4
end


end


end Recovery_F_856d7d074387c7cee9ad6a57
