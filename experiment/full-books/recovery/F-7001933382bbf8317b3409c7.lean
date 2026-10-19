import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap08.Algorithm_8_3
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_7001933382bbf8317b3409c7




                                                                               

universe u

noncomputable section

section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

                                                                                                
                                                                                                   
                                                                                                   
                                                                                                  

                                                                                                
                                                                                          
                                                                
                                        

def recovered_0 (C : Set E)
    (hC_nonempty : C.Nonempty) (hC_closed : IsClosed C) (hC_convex : Convex ℝ C)
    (g : ℕ → C → E) (t : ℕ → ℝ) (x0 : C) : ℕ → C
  | 0 => x0
  | k + 1 =>
                                                                                                    
                                                                                  
      let xk := projected_subgradient_method C hC_nonempty hC_closed hC_convex g t x0 k
      metricProjection C hC_nonempty hC_closed hC_convex
        ((xk : E) - t k • g k xk)

                                                                                              
                                                                                               
                                                   

example : @recovered_0 = @_root_.projected_subgradient_method := by
  funext E instNorm instInner instComplete C hne hclosed hconvex g t x0 k
  cases k <;> rfl
#print axioms recovered_0

abbrev recovered_1 (C : Set E)
    (hC_nonempty : C.Nonempty) (hC_closed : IsClosed C) (hC_convex : Convex ℝ C)
    (g : ℕ → C → E) (t : ℕ → ℝ) (x0 : C) : ℕ → E :=
  fun k ↦ projected_subgradient_method C hC_nonempty hC_closed hC_convex g t x0 k

                                                                                                 
                                                                                           
                                                                 

example : @recovered_1 = @_root_.projected_subgradient_method_iterate := rfl
#print axioms recovered_1

def recovered_2
    (f : E → ℝ) (C : Set E) (hC_nonempty : C.Nonempty) (hC_closed : IsClosed C)
    (hC_convex : Convex ℝ C) (g : ℕ → C → E) (t : ℕ → ℝ) (x0 : C) : Prop :=
  ∀ k,
    g k (projected_subgradient_method C hC_nonempty hC_closed hC_convex g t x0 k) ∈
        euclideanSubdifferentialAt f
          (projected_subgradient_method C hC_nonempty hC_closed hC_convex g t x0 k) ∧
      0 < t k

                                                                                          
                                                                                          

example : @recovered_2 = @_root_.projected_subgradient_method_is_admissible := rfl
#print axioms recovered_2

theorem recovered_3 (C : Set E) (hC_nonempty : C.Nonempty)
    (hC_closed : IsClosed C) (hC_convex : Convex ℝ C) (g : ℕ → C → E) (t : ℕ → ℝ) (x0 : C) :
    projected_subgradient_method C hC_nonempty hC_closed hC_convex g t x0 0 = x0 := by
  first
  | exact _root_.projected_subgradient_method_zero
  | exact _root_.projected_subgradient_method_zero (C := C) (hC_nonempty := hC_nonempty) (hC_closed := hC_closed) (hC_convex := hC_convex) (g := g) (t := t) (x0 := x0)
  | solve | apply _root_.projected_subgradient_method_zero <;> assumption

#print axioms recovered_3

theorem recovered_4 (C : Set E) (hC_nonempty : C.Nonempty)
    (hC_closed : IsClosed C) (hC_convex : Convex ℝ C) (g : ℕ → C → E) (t : ℕ → ℝ) (x0 : C)
    (k : ℕ) :
    projected_subgradient_method C hC_nonempty hC_closed hC_convex g t x0 (k + 1) =
      metricProjection C hC_nonempty hC_closed hC_convex
        ((projected_subgradient_method C hC_nonempty hC_closed hC_convex g t x0 k : E) -
          t k • g k (projected_subgradient_method C hC_nonempty hC_closed hC_convex g t x0 k)) := by
  first
  | exact _root_.projected_subgradient_method_succ
  | exact _root_.projected_subgradient_method_succ (C := C) (hC_nonempty := hC_nonempty) (hC_closed := hC_closed) (hC_convex := hC_convex) (g := g) (t := t) (x0 := x0) (k := k)
  | solve | apply _root_.projected_subgradient_method_succ <;> assumption

#print axioms recovered_4

@[simp] theorem recovered_5 (C : Set E) (hC_nonempty : C.Nonempty)
    (hC_closed : IsClosed C) (hC_convex : Convex ℝ C) (g : ℕ → C → E) (t : ℕ → ℝ) (x0 : C) :
    projected_subgradient_method_iterate C hC_nonempty hC_closed hC_convex g t x0 0 = x0 := by
  first
  | exact _root_.projected_subgradient_method_iterate_zero
  | exact _root_.projected_subgradient_method_iterate_zero (C := C) (hC_nonempty := hC_nonempty) (hC_closed := hC_closed) (hC_convex := hC_convex) (g := g) (t := t) (x0 := x0)
  | solve | apply _root_.projected_subgradient_method_iterate_zero <;> assumption

#print axioms recovered_5

theorem recovered_6 (C : Set E) (hC_nonempty : C.Nonempty)
    (hC_closed : IsClosed C) (hC_convex : Convex ℝ C) (g : ℕ → C → E) (t : ℕ → ℝ) (x0 : C)
    (k : ℕ) :
    projected_subgradient_method_iterate C hC_nonempty hC_closed hC_convex g t x0 (k + 1) =
      metricProjection C hC_nonempty hC_closed hC_convex
        (projected_subgradient_method_iterate C hC_nonempty hC_closed hC_convex g t x0 k -
          t k • g k (projected_subgradient_method C hC_nonempty hC_closed hC_convex g t x0 k)) := by
  first
  | exact _root_.projected_subgradient_method_iterate_succ
  | exact _root_.projected_subgradient_method_iterate_succ (C := C) (hC_nonempty := hC_nonempty) (hC_closed := hC_closed) (hC_convex := hC_convex) (g := g) (t := t) (x0 := x0) (k := k)
  | solve | apply _root_.projected_subgradient_method_iterate_succ <;> assumption

#print axioms recovered_6

theorem recovered_7
    {f : E → ℝ} {C : Set E} {hC_nonempty : C.Nonempty} {hC_closed : IsClosed C}
    {hC_convex : Convex ℝ C} {g : ℕ → C → E} {t : ℕ → ℝ} {x0 : C}
    (h : projected_subgradient_method_is_admissible f C hC_nonempty hC_closed hC_convex g t x0)
    (k : ℕ) :
    g k (projected_subgradient_method C hC_nonempty hC_closed hC_convex g t x0 k) ∈
      euclideanSubdifferentialAt f
        (projected_subgradient_method C hC_nonempty hC_closed hC_convex g t x0 k) := by
  first
  | exact _root_.projected_subgradient_method_subgradient_mem
  | exact _root_.projected_subgradient_method_subgradient_mem (f := f) (C := C) (hC_nonempty := hC_nonempty) (hC_closed := hC_closed) (hC_convex := hC_convex) (g := g) (t := t) (x0 := x0) (h := h) (k := k)
  | solve | apply _root_.projected_subgradient_method_subgradient_mem <;> assumption

#print axioms recovered_7

theorem recovered_8
    {f : E → ℝ} {C : Set E} {hC_nonempty : C.Nonempty} {hC_closed : IsClosed C}
    {hC_convex : Convex ℝ C} {g : ℕ → C → E} {t : ℕ → ℝ} {x0 : C}
    (h : projected_subgradient_method_is_admissible f C hC_nonempty hC_closed hC_convex g t x0)
    (k : ℕ) :
    0 < t k := by
  first
  | exact _root_.projected_subgradient_method_stepsize_pos
  | exact _root_.projected_subgradient_method_stepsize_pos (f := f) (C := C) (hC_nonempty := hC_nonempty) (hC_closed := hC_closed) (hC_convex := hC_convex) (g := g) (t := t) (x0 := x0) (h := h) (k := k)
  | solve | apply _root_.projected_subgradient_method_stepsize_pos <;> assumption

#print axioms recovered_8
end


end


end Recovery_F_7001933382bbf8317b3409c7
