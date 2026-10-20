import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap08.Corollary_8_43
import FirstOrderMethodsOptimization_Beck_2017.Chap08.Assumption_8_41
import FirstOrderMethodsOptimization_Beck_2017.Chap08.Definition_8_20
import FirstOrderMethodsOptimization_Beck_2017.Chap08.Theorem_8_20
import FirstOrderMethodsOptimization_Beck_2017.Chap08.Theorem_8_42
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_3a5de51153ab623b272020c3






                                                                               

noncomputable section

universe u

section

variable {E : Type u} [AddCommMonoid E] [Module ℝ E]
variable {m : ℕ} [NeZero m]
variable {X XStar : Set E} {f : E → ℝ} {g : Fin m → E → ℝ} {fOpt : ℝ}

local notation "Λ" => EuclideanSpace ℝ (Fin m)
local notation "q" => lagrangian_dual_objective X f (dual_constraint_vector g)

                                                                                               
                                                                                          
                                                            
                                                                           
                                                                                   
                                                                                     
                                                                           

                                                                                             
                                                                                                
                                                                                                 
                                                       
                                                                                           
                                            
                                                                                          

theorem recovered_0
    (h_problem : IsDualProjectedSubgradientProblem X XStar f g fOpt)
    {xBar : E} (hxBar : xBar ∈ X) (hgBar : ∀ i : Fin m, g i xBar < 0)
    {lam : Λ}
    (hLam : lam ∈ dual_problem_feasible_set m ∧ IsMaxOn q (dual_problem_feasible_set m) lam) :
    ‖lam‖ ≤ (f xBar - fOpt) / strict_feasibility_margin g xBar := by
  first
  | exact _root_.norm_le_div_strict_feasibility_margin_of_dual_optimal_multiplier
  | exact _root_.norm_le_div_strict_feasibility_margin_of_dual_optimal_multiplier (h_problem := h_problem) (xBar := xBar) (hxBar := hxBar) (hgBar := hgBar) (lam := lam) (hLam := hLam)
  | solve | apply _root_.norm_le_div_strict_feasibility_margin_of_dual_optimal_multiplier <;> assumption
  | solve | symm; apply _root_.norm_le_div_strict_feasibility_margin_of_dual_optimal_multiplier <;> assumption

#print axioms recovered_0
end


end


end Recovery_F_3a5de51153ab623b272020c3
