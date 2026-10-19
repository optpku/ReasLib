import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap08.Algorithm_8_11
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_47dc794fa5e8a7289eaff22b





                                                                               

universe u

open scoped BigOperators
open Metric
open Bornology
open InnerProductSpace (toDualMap)

noncomputable section

section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

                                                                                             
                                                                                                  
                                                                                                
                                                                                             
                                                                                          
                 

                                                                                          
                                             

def recovered_0 {m : ℕ} {C : Set E}
    (g : ℕ → C → Fin m → E) (k : ℕ) (x : C) : E :=
  ∑ i : Fin m, g k x i

                                                                                  
                                 

example : @recovered_0 = @_root_.finite_sum_selected_subgradient := rfl
#print axioms recovered_0

def recovered_1 {m : ℕ} {C : Set E}
    (Θ : ℝ) (g : ℕ → C → Fin m → E) (k : ℕ) (x : C) : ℝ :=
  Real.sqrt (2 * Θ) /
    (‖finite_sum_selected_subgradient g k x‖ * Real.sqrt (k + 1 : ℝ))

                                                                                           
                                                                                             
                                                                                   
                                                                           

example : @recovered_1 = @_root_.finite_sum_projected_subgradient_stepsize := rfl
#print axioms recovered_1

def recovered_2 {m : ℕ} (C : Set E)
    (hC_nonempty : C.Nonempty) (hC_closed : IsClosed C) (hC_convex : Convex ℝ C)
    (Θ : ℝ) (g : ℕ → C → Fin m → E) (x0 : C) : ℕ → C
  | 0 => x0
  | k + 1 =>
                                                                                            
                                                                                          
      let xk :=
        finite_sum_projected_subgradient_method C hC_nonempty hC_closed hC_convex Θ g x0 k
      metricProjection C hC_nonempty hC_closed hC_convex
        ((xk : E) -
          finite_sum_projected_subgradient_stepsize Θ g k xk •
            finite_sum_selected_subgradient g k xk)

                                                                                                 
                                                                                                 
                                                                         

example : @recovered_2 = @_root_.finite_sum_projected_subgradient_method := by
  funext E instNorm instInner instComplete m C hne hclosed hconvex Theta g x0 k
  cases k <;> rfl
#print axioms recovered_2

def recovered_3 {m : ℕ}
    (f : Fin m → E → ℝ) (C : Set E)
    (hC_nonempty : C.Nonempty) (hC_closed : IsClosed C) (hC_convex : Convex ℝ C)
    (Θ : ℝ) (g : ℕ → C → Fin m → E) (x0 : C) : Prop :=
  ∀ k,
    (∀ i : Fin m,
      g k (finite_sum_projected_subgradient_method C hC_nonempty hC_closed hC_convex Θ g x0 k) i ∈
        euclideanSubdifferentialAt (f i)
          (finite_sum_projected_subgradient_method C hC_nonempty hC_closed hC_convex Θ g x0 k :
            E)) ∧
    finite_sum_selected_subgradient g k
        (finite_sum_projected_subgradient_method C hC_nonempty hC_closed hC_convex Θ g x0 k) ≠ 0


example : @recovered_3 = @_root_.finite_sum_projected_subgradient_method_is_admissible := rfl
#print axioms recovered_3
section

variable {m : ℕ}
variable (C : Set E) (hC_nonempty : C.Nonempty) (hC_closed : IsClosed C) (hC_convex : Convex ℝ C)
variable (Θ : ℝ) (g : ℕ → C → Fin m → E) (x0 : C)

local notation "x[" k "]" =>
  finite_sum_projected_subgradient_method C hC_nonempty hC_closed hC_convex Θ g x0 k

                                                   
                                                    
                                                                                           
         

@[simp] theorem recovered_4 :
    x[0] = x0 := by
  first
  | exact _root_.finite_sum_projected_subgradient_method_zero
  | solve | apply _root_.finite_sum_projected_subgradient_method_zero <;> assumption

#print axioms recovered_4

theorem recovered_5 (k : ℕ) :
    x[k + 1] =
      metricProjection C hC_nonempty hC_closed hC_convex
        ((x[k] : E) -
          (Real.sqrt (2 * Θ) /
              (‖∑ i : Fin m, g k (x[k]) i‖ * Real.sqrt (k + 1 : ℝ))) •
            ∑ i : Fin m, g k (x[k]) i) := by
  first
  | exact _root_.finite_sum_projected_subgradient_method_succ
  | exact _root_.finite_sum_projected_subgradient_method_succ (k := k)
  | solve | apply _root_.finite_sum_projected_subgradient_method_succ <;> assumption

#print axioms recovered_5

theorem recovered_6
    {f : Fin m → E → ℝ}
    (h :
      finite_sum_projected_subgradient_method_is_admissible
        f C hC_nonempty hC_closed hC_convex Θ g x0)
    (k : ℕ) (i : Fin m) :
    g k (x[k]) i ∈ euclideanSubdifferentialAt (f i) (x[k] : E) := by
  first
  | exact _root_.finite_sum_projected_subgradient_method_component_mem
  | exact _root_.finite_sum_projected_subgradient_method_component_mem (f := f) (h := h) (k := k) (i := i)
  | solve | apply _root_.finite_sum_projected_subgradient_method_component_mem <;> assumption

#print axioms recovered_6

theorem recovered_7
    {f : Fin m → E → ℝ}
    (h :
      finite_sum_projected_subgradient_method_is_admissible
        f C hC_nonempty hC_closed hC_convex Θ g x0)
    (k : ℕ) :
    ∑ i : Fin m, g k (x[k]) i ≠ 0 := by
  first
  | exact _root_.finite_sum_projected_subgradient_method_aggregate_ne_zero
  | exact _root_.finite_sum_projected_subgradient_method_aggregate_ne_zero (f := f) (h := h) (k := k)
  | solve | apply _root_.finite_sum_projected_subgradient_method_aggregate_ne_zero <;> assumption

#print axioms recovered_7
end

end


end


end Recovery_F_47dc794fa5e8a7289eaff22b
