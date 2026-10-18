import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap12.Algorithm_12_7
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_ea7e470f743c5ee057990075





                                                                               

open scoped BigOperators

noncomputable section

universe u

                                                                                            
                                                                                                  
                   

                                                                
                                                                                             
            
                                                                                                  
                          
                              
                                                                                                 
                                                                                                 
                                                                                                  
                                                                                               
                   

                                                                                     
                                                                                                 
                                                                                         
                                          

section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E] {p : ℕ}

                                                                                         
                                                                 

theorem recovered_0
    (L : DualBasedProximalGradientDualStepsizeParameter (dual_block_duplication E p) 1) :
    (p : ℝ) ≤ (L : ℝ) := by
  first
  | exact _root_.finite_intersection_projection_stepsize_lower_bound
  | exact _root_.finite_intersection_projection_stepsize_lower_bound (L := L)
  | solve | apply _root_.finite_intersection_projection_stepsize_lower_bound <;> assumption

#print axioms recovered_0
end

section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {p : ℕ}

                                                                                            
                                                                                         
                          
                          
                                                                   
                                

def recovered_1
    (C : Fin p → Set E) (hC_nonempty : ∀ i, (C i).Nonempty) (hC_closed : ∀ i, IsClosed (C i))
    (hC_convex : ∀ i, Convex ℝ (C i))
    (L : DualBasedProximalGradientDualStepsizeParameter (dual_block_duplication E p) 1)
    (d : E) (y0 : Fin p → E) :
    ℕ → Fin p → E
  | 0 => y0
  | k + 1 =>
      let yk :=
        finite_intersection_dual_projection_gradient_method
          C hC_nonempty hC_closed hC_convex L d y0 k
      finite_intersection_projection_dual_update C hC_nonempty hC_closed hC_convex L
        (finite_intersection_projection_primal_point d yk) yk

                                                                                              
                                                                                  

example : @recovered_1 = @_root_.finite_intersection_dual_projection_gradient_method := by
  funext E instNorm instSpace instNontrivial p C hne hclosed hconvex L d y0 k
  cases k <;> rfl
#print axioms recovered_1

def recovered_2
    (C : Fin p → Set E) (hC_nonempty : ∀ i, (C i).Nonempty) (hC_closed : ∀ i, IsClosed (C i))
    (hC_convex : ∀ i, Convex ℝ (C i))
    (L : DualBasedProximalGradientDualStepsizeParameter (dual_block_duplication E p) 1)
    (d : E) (y0 : Fin p → E) :
    ℕ → E :=
  fun k ↦
    finite_intersection_projection_primal_point d
      (finite_intersection_dual_projection_gradient_method
        C hC_nonempty hC_closed hC_convex L d y0 k)


example : @recovered_2 = @_root_.finite_intersection_dual_projection_gradient_primal_iterates := rfl
#print axioms recovered_2
section

variable (C : Fin p → Set E) (hC_nonempty : ∀ i, (C i).Nonempty) (hC_closed : ∀ i, IsClosed (C i))
variable (hC_convex : ∀ i, Convex ℝ (C i))
variable (L : DualBasedProximalGradientDualStepsizeParameter (dual_block_duplication E p) 1)
variable (d : E) (y0 : Fin p → E)

local notation "y[" k "]" =>
  finite_intersection_dual_projection_gradient_method
    C hC_nonempty hC_closed hC_convex L d y0 k

local notation "x[" k "]" =>
  finite_intersection_dual_projection_gradient_primal_iterates
    C hC_nonempty hC_closed hC_convex L d y0 k

                                                                                          

@[simp] theorem recovered_3 :
    y[0] = y0 := by
  first
  | exact _root_.finite_intersection_dual_projection_gradient_method_zero
  | solve | apply _root_.finite_intersection_dual_projection_gradient_method_zero <;> assumption

#print axioms recovered_3

theorem recovered_4 (k : ℕ) :
    x[k] = finite_intersection_projection_primal_point d y[k] := by
  first
  | exact _root_.finite_intersection_dual_projection_gradient_primal_iterates_eq
  | exact _root_.finite_intersection_dual_projection_gradient_primal_iterates_eq (k := k)
  | solve | apply _root_.finite_intersection_dual_projection_gradient_primal_iterates_eq <;> assumption

#print axioms recovered_4

theorem recovered_5 (k : ℕ) :
    y[k + 1] =
      finite_intersection_projection_dual_update C hC_nonempty hC_closed hC_convex L x[k] y[k] := by
  first
  | exact _root_.finite_intersection_dual_projection_gradient_method_succ
  | exact _root_.finite_intersection_dual_projection_gradient_method_succ (k := k)
  | solve | apply _root_.finite_intersection_dual_projection_gradient_method_succ <;> assumption

#print axioms recovered_5
end

end


end


end Recovery_F_ea7e470f743c5ee057990075
