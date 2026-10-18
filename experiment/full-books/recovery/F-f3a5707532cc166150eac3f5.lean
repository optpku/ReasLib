import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap12.Proposition_12_7
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_f3a5707532cc166150eac3f5




                                                                               

noncomputable section

open scoped BigOperators

universe u

                                                                                                 
                                                                                         
                                

                                               
                                                                   
                                                  
                                                        
                                                               

                                                                                             
                                                                                   

section Proposition127Part1

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E]

                                                                                       
              
recall dual_block_duplication_opNorm_sq

end Proposition127Part1

section Proposition127Adjoint

variable {E : Type u}
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

                                                  
                                                                                                  
                                           
                                                                                        
                                                    
@[simp]

theorem recovered_0
    {p : ℕ} (y : PiLp (2 : ENNReal) (fun _ : Fin p ↦ E)) :
    (dual_block_duplication E p).adjoint y =
      ∑ i : Fin p, y i := by
  first
  | exact _root_.dual_block_duplication_adjoint_apply
  | exact _root_.dual_block_duplication_adjoint_apply (p := p) (y := y)
  | solve | apply _root_.dual_block_duplication_adjoint_apply <;> assumption

#print axioms recovered_0
end Proposition127Adjoint

section Proposition127LinearAdjoint

variable {E : Type u}
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

                                                                                           
                                                                                           

theorem recovered_1
    {p : ℕ} (y : PiLp (2 : ENNReal) (fun _ : Fin p ↦ E)) :
    ((dual_block_duplication E p).toLinearMap).adjoint y =
      ∑ i : Fin p, y i := by
  first
  | exact _root_.dual_block_duplication_linear_adjoint_apply
  | exact _root_.dual_block_duplication_linear_adjoint_apply (p := p) (y := y)
  | solve | apply _root_.dual_block_duplication_linear_adjoint_apply <;> assumption

#print axioms recovered_1
end Proposition127LinearAdjoint

section Proposition127Prox

variable {E : Type u} [NormedAddCommGroup E]

                                                                               
                                                            
                                                    
                                                             
                                                                                             
                                                                                                  
           

theorem recovered_2
    {p : ℕ} (g : E → EReal) (hg_proper : IsProperExtendedRealFunction g)
    (v y : PiLp (2 : ENNReal) (fun _ : Fin p ↦ E)) :
    prox[PiLp.separableSum (fun _ : Fin p ↦ g)] v = {y} ↔
      ∀ i : Fin p, prox[g] (v i) = {y i} := by
  first
  | exact _root_.prox_block_separable_regularizer_eq_singleton_iff_coordinatewise
  | exact _root_.prox_block_separable_regularizer_eq_singleton_iff_coordinatewise (p := p) (g := g) (hg_proper := hg_proper) (v := v) (y := y)
  | solve | apply _root_.prox_block_separable_regularizer_eq_singleton_iff_coordinatewise <;> assumption

#print axioms recovered_2

theorem recovered_3
    {p : ℕ} (g : E → EReal) (hg_proper : IsProperExtendedRealFunction g)
    (v : PiLp (2 : ENNReal) (fun _ : Fin p ↦ E)) :
    prox[PiLp.separableSum (fun _ : Fin p ↦ g)] v =
      {y : PiLp (2 : ENNReal) (fun _ : Fin p ↦ E) | ∀ i : Fin p, y i ∈ prox[g] (v i)} := by
  first
  | exact _root_.prox_block_separable_regularizer_eq_coordinatewise
  | exact _root_.prox_block_separable_regularizer_eq_coordinatewise (p := p) (g := g) (hg_proper := hg_proper) (v := v)
  | solve | apply _root_.prox_block_separable_regularizer_eq_coordinatewise <;> assumption

#print axioms recovered_3
end Proposition127Prox


end


end Recovery_F_f3a5707532cc166150eac3f5
