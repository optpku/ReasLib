import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap09.Definition_9_3
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_ee05b421b0f55346b4065092






                                                                               

universe u

open scoped Gradient

noncomputable section

section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

                                                                                              
                                                                                               
                                                                                                 
                                                                         
                                                                      
                                                                                          
                                                                                              
                                                                                            
                                                                

                                                                                     
                                                                                               
                                                                                               
                                                       

def recovered_0 (ω : E → ℝ) (x g : E) (t : ℝ) : E → ℝ :=
  fun y ↦ inner ℝ (t • g - ∇ ω x) y + ω y

                                                                                         
                                                        

example : @recovered_0 = @_root_.mirror_descent_update_objective := rfl
#print axioms recovered_0

@[simp] theorem recovered_1
    (ω : E → ℝ) (x g y : E) (t : ℝ) :
    mirror_descent_update_objective ω x g t y =
      inner ℝ (t • g - ∇ ω x) y + ω y := by
  first
  | exact _root_.mirror_descent_update_objective_apply
  | exact _root_.mirror_descent_update_objective_apply (ω := ω) (x := x) (g := g) (y := y) (t := t)
  | solve | apply _root_.mirror_descent_update_objective_apply <;> assumption

#print axioms recovered_1

def recovered_2
    (f ω : E → ℝ) (C : Set E) (x g : ℕ → E) (t : ℕ → ℝ) : Prop :=
  ∀ k,
    x k ∈ C ∩ subdifferential_domain ω.toEReal ∧
      g k ∈ euclideanSubdifferentialAt f (x k) ∧
      0 < t k ∧
      IsMinOn (mirror_descent_update_objective ω (x k) (g k) (t k)) C (x (k + 1))

                                                            
                                                                         
                                                                                                  
                                                      

example : @recovered_2 = @_root_.is_mirror_descent_trajectory := rfl
#print axioms recovered_2

theorem recovered_3
    {f ω : E → ℝ} {C : Set E} {x g : ℕ → E} {t : ℕ → ℝ}
    (h : is_mirror_descent_trajectory f ω C x g t) (k : ℕ) :
    x k ∈ C ∩ subdifferential_domain ω.toEReal ∧
      g k ∈ euclideanSubdifferentialAt f (x k) ∧
      0 < t k ∧
      IsMinOn (mirror_descent_update_objective ω (x k) (g k) (t k)) C (x (k + 1)) := by
  first
  | exact _root_.is_mirror_descent_trajectory_step
  | exact _root_.is_mirror_descent_trajectory_step (f := f) (ω := ω) (C := C) (x := x) (g := g) (t := t) (h := h) (k := k)
  | solve | apply _root_.is_mirror_descent_trajectory_step <;> assumption

#print axioms recovered_3

theorem is_mirror_descent_trajectory.recovered_4
    {f ω : E → ℝ} {C : Set E} {x g : ℕ → E} {t : ℕ → ℝ}
    (h : is_mirror_descent_trajectory f ω C x g t) (k : ℕ) :
    x k ∈ C := by
  first
  | exact _root_.is_mirror_descent_trajectory.mem_feasible_set
  | exact _root_.is_mirror_descent_trajectory.mem_feasible_set (f := f) (ω := ω) (C := C) (x := x) (g := g) (t := t) (h := h) (k := k)
  | solve | apply _root_.is_mirror_descent_trajectory.mem_feasible_set <;> assumption

#print axioms is_mirror_descent_trajectory.recovered_4

theorem is_mirror_descent_trajectory.recovered_5
    {f ω : E → ℝ} {C : Set E} {x g : ℕ → E} {t : ℕ → ℝ}
    (h : is_mirror_descent_trajectory f ω C x g t) (k : ℕ) :
    x k ∈ subdifferential_domain ω.toEReal := by
  first
  | exact _root_.is_mirror_descent_trajectory.mem_subdifferential_domain
  | exact _root_.is_mirror_descent_trajectory.mem_subdifferential_domain (f := f) (ω := ω) (C := C) (x := x) (g := g) (t := t) (h := h) (k := k)
  | solve | apply _root_.is_mirror_descent_trajectory.mem_subdifferential_domain <;> assumption

#print axioms is_mirror_descent_trajectory.recovered_5

theorem is_mirror_descent_trajectory.recovered_6
    {f ω : E → ℝ} {C : Set E} {x g : ℕ → E} {t : ℕ → ℝ}
    (h : is_mirror_descent_trajectory f ω C x g t) (k : ℕ) :
    g k ∈ euclideanSubdifferentialAt f (x k) := by
  first
  | exact _root_.is_mirror_descent_trajectory.subgradient_mem
  | exact _root_.is_mirror_descent_trajectory.subgradient_mem (f := f) (ω := ω) (C := C) (x := x) (g := g) (t := t) (h := h) (k := k)
  | solve | apply _root_.is_mirror_descent_trajectory.subgradient_mem <;> assumption

#print axioms is_mirror_descent_trajectory.recovered_6

theorem is_mirror_descent_trajectory.recovered_7
    {f ω : E → ℝ} {C : Set E} {x g : ℕ → E} {t : ℕ → ℝ}
    (h : is_mirror_descent_trajectory f ω C x g t) (k : ℕ) :
    0 < t k := by
  first
  | exact _root_.is_mirror_descent_trajectory.stepsize_pos
  | exact _root_.is_mirror_descent_trajectory.stepsize_pos (f := f) (ω := ω) (C := C) (x := x) (g := g) (t := t) (h := h) (k := k)
  | solve | apply _root_.is_mirror_descent_trajectory.stepsize_pos <;> assumption

#print axioms is_mirror_descent_trajectory.recovered_7

theorem is_mirror_descent_trajectory.recovered_8
    {f ω : E → ℝ} {C : Set E} {x g : ℕ → E} {t : ℕ → ℝ}
    (h : is_mirror_descent_trajectory f ω C x g t) (k : ℕ) :
    IsMinOn (mirror_descent_update_objective ω (x k) (g k) (t k)) C (x (k + 1)) := by
  first
  | exact _root_.is_mirror_descent_trajectory.isMinOn
  | exact _root_.is_mirror_descent_trajectory.isMinOn (f := f) (ω := ω) (C := C) (x := x) (g := g) (t := t) (h := h) (k := k)
  | solve | apply _root_.is_mirror_descent_trajectory.isMinOn <;> assumption

#print axioms is_mirror_descent_trajectory.recovered_8
end


end


end Recovery_F_ee05b421b0f55346b4065092
