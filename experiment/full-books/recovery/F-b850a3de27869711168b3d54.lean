import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap09.Definition_9_6
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Definition_3_6
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Theorem_3_1
import ReasLib.Analysis.Optimization.MirrorDescent
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_b850a3de27869711168b3d54




                                                                               

noncomputable section

universe u

section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

                                                                                              
                                                                                               
                                                                                              
                                                                                              
                                                                
                                                                                          
                                                                                                  
                                                                                                
                

                                                                                                  

def recovered_0
    (ω : E → EReal) (xk : E) (s : StrongDual ℝ E) (t : ℝ) : StrongDual ℝ E :=
  t • s - fderiv ℝ (fun y ↦ (ω y).toReal) xk

                                                                                                 
                                         
                                                                                  
                        

example : @recovered_0 = (by first | exact @_root_.mirror_c_problem_functional | (apply _root_.mirror_c_problem_functional <;> assumption) | (intros; apply _root_.mirror_c_problem_functional <;> assumption)) := rfl
#print axioms recovered_0

@[simp] theorem recovered_1
    (ω : E → EReal) (xk x : E) (s : StrongDual ℝ E) (t : ℝ) :
    mirror_c_problem_functional ω xk s t x =
      t * s x - fderiv ℝ (fun y ↦ (ω y).toReal) xk x := by
  first
  | exact _root_.mirror_c_problem_functional_apply
  | exact _root_.mirror_c_problem_functional_apply (ω := ω) (xk := xk) (x := x) (s := s) (t := t)
  | solve | apply _root_.mirror_c_problem_functional_apply <;> assumption
  | solve | symm; apply _root_.mirror_c_problem_functional_apply <;> assumption

#print axioms recovered_1

def recovered_2
    (g ω : E → EReal) (xk : E) (s : StrongDual ℝ E) (t : ℝ) : E → EReal :=
  fun x ↦
    (((mirror_c_problem_functional ω xk s t x : ℝ) : EReal) +
      (t : EReal) * g x) +
      ω x

                                                                                          
                              
                                                                           
                                                                           

example : @recovered_2 = (by first | exact @_root_.mirror_c_update_objective | (apply _root_.mirror_c_update_objective <;> assumption) | (intros; apply _root_.mirror_c_update_objective <;> assumption)) := rfl
#print axioms recovered_2

@[simp] theorem recovered_3
    (g ω : E → EReal) (xk x : E) (s : StrongDual ℝ E) (t : ℝ) :
    mirror_c_update_objective g ω xk s t x =
      (((mirror_c_problem_functional ω xk s t x : ℝ) : EReal) +
        (t : EReal) * g x) +
        ω x := by
  first
  | exact _root_.mirror_c_update_objective_apply
  | exact _root_.mirror_c_update_objective_apply (g := g) (ω := ω) (xk := xk) (x := x) (s := s) (t := t)
  | solve | apply _root_.mirror_c_update_objective_apply <;> assumption
  | solve | symm; apply _root_.mirror_c_update_objective_apply <;> assumption

#print axioms recovered_3

def recovered_4
    (f g ω : E → EReal) (x : ℕ → E) (s : ℕ → StrongDual ℝ E) (t : ℕ → ℝ) : Prop :=
  ∀ k,
    x k ∈ effective_domain g ∩ subdifferential_domain ω ∧
      s k ∈ ∂ₛ f(x k) ∧
      0 < t k ∧
      IsMinOn (mirror_c_update_objective g ω (x k) (s k) (t k)) Set.univ (x (k + 1))

                                                            
                                                                   
                                                                                                   
                                             

example : @recovered_4 = (by first | exact @_root_.is_mirror_c_trajectory | (apply _root_.is_mirror_c_trajectory <;> assumption) | (intros; apply _root_.is_mirror_c_trajectory <;> assumption)) := rfl
#print axioms recovered_4

theorem recovered_5
    {f g ω : E → EReal} {x : ℕ → E} {s : ℕ → StrongDual ℝ E} {t : ℕ → ℝ}
    (h : is_mirror_c_trajectory f g ω x s t) (k : ℕ) :
    x k ∈ effective_domain g ∩ subdifferential_domain ω ∧
      s k ∈ ∂ₛ f(x k) ∧
      0 < t k ∧
      IsMinOn (mirror_c_update_objective g ω (x k) (s k) (t k)) Set.univ (x (k + 1)) := by
  first
  | exact _root_.is_mirror_c_trajectory_step
  | exact _root_.is_mirror_c_trajectory_step (f := f) (g := g) (ω := ω) (x := x) (s := s) (t := t) (h := h) (k := k)
  | solve | apply _root_.is_mirror_c_trajectory_step <;> assumption
  | solve | symm; apply _root_.is_mirror_c_trajectory_step <;> assumption

#print axioms recovered_5

theorem is_mirror_c_trajectory.recovered_6
    {f g ω : E → EReal} {x : ℕ → E} {s : ℕ → StrongDual ℝ E} {t : ℕ → ℝ}
    (h : is_mirror_c_trajectory f g ω x s t) (k : ℕ) :
    x k ∈ effective_domain g := by
  first
  | exact _root_.is_mirror_c_trajectory.mem_effective_domain
  | exact _root_.is_mirror_c_trajectory.mem_effective_domain (f := f) (g := g) (ω := ω) (x := x) (s := s) (t := t) (h := h) (k := k)
  | solve | apply _root_.is_mirror_c_trajectory.mem_effective_domain <;> assumption
  | solve | symm; apply _root_.is_mirror_c_trajectory.mem_effective_domain <;> assumption

#print axioms is_mirror_c_trajectory.recovered_6

theorem is_mirror_c_trajectory.recovered_7
    {f g ω : E → EReal} {x : ℕ → E} {s : ℕ → StrongDual ℝ E} {t : ℕ → ℝ}
    (h : is_mirror_c_trajectory f g ω x s t) (k : ℕ) :
    x k ∈ subdifferential_domain ω := by
  first
  | exact _root_.is_mirror_c_trajectory.mem_subdifferential_domain
  | exact _root_.is_mirror_c_trajectory.mem_subdifferential_domain (f := f) (g := g) (ω := ω) (x := x) (s := s) (t := t) (h := h) (k := k)
  | solve | apply _root_.is_mirror_c_trajectory.mem_subdifferential_domain <;> assumption
  | solve | symm; apply _root_.is_mirror_c_trajectory.mem_subdifferential_domain <;> assumption

#print axioms is_mirror_c_trajectory.recovered_7

theorem is_mirror_c_trajectory.recovered_8
    {f g ω : E → EReal} {x : ℕ → E} {s : ℕ → StrongDual ℝ E} {t : ℕ → ℝ}
    (h : is_mirror_c_trajectory f g ω x s t) (k : ℕ) :
    s k ∈ ∂ₛ f(x k) := by
  first
  | exact _root_.is_mirror_c_trajectory.subgradient_mem
  | exact _root_.is_mirror_c_trajectory.subgradient_mem (f := f) (g := g) (ω := ω) (x := x) (s := s) (t := t) (h := h) (k := k)
  | solve | apply _root_.is_mirror_c_trajectory.subgradient_mem <;> assumption
  | solve | symm; apply _root_.is_mirror_c_trajectory.subgradient_mem <;> assumption

#print axioms is_mirror_c_trajectory.recovered_8

theorem is_mirror_c_trajectory.recovered_9
    {f g ω : E → EReal} {x : ℕ → E} {s : ℕ → StrongDual ℝ E} {t : ℕ → ℝ}
    (h : is_mirror_c_trajectory f g ω x s t) (k : ℕ) :
    0 < t k := by
  first
  | exact _root_.is_mirror_c_trajectory.stepsize_pos
  | exact _root_.is_mirror_c_trajectory.stepsize_pos (f := f) (g := g) (ω := ω) (x := x) (s := s) (t := t) (h := h) (k := k)
  | solve | apply _root_.is_mirror_c_trajectory.stepsize_pos <;> assumption
  | solve | symm; apply _root_.is_mirror_c_trajectory.stepsize_pos <;> assumption

#print axioms is_mirror_c_trajectory.recovered_9

theorem is_mirror_c_trajectory.recovered_10
    {f g ω : E → EReal} {x : ℕ → E} {s : ℕ → StrongDual ℝ E} {t : ℕ → ℝ}
    (h : is_mirror_c_trajectory f g ω x s t) (k : ℕ) :
    IsMinOn (mirror_c_update_objective g ω (x k) (s k) (t k)) Set.univ (x (k + 1)) := by
  first
  | exact _root_.is_mirror_c_trajectory.isMinOn
  | exact _root_.is_mirror_c_trajectory.isMinOn (f := f) (g := g) (ω := ω) (x := x) (s := s) (t := t) (h := h) (k := k)
  | solve | apply _root_.is_mirror_c_trajectory.isMinOn <;> assumption
  | solve | symm; apply _root_.is_mirror_c_trajectory.isMinOn <;> assumption

#print axioms is_mirror_c_trajectory.recovered_10
end


end


end Recovery_F_b850a3de27869711168b3d54
