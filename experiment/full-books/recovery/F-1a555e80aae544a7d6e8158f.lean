import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap08.Lemma_8_44
import FirstOrderMethodsOptimization_Beck_2017.Chap08.Assumption_8_41
import ReasLib.Analysis.Optimization.FeasibleSet
import ReasLib.Analysis.Optimization.Lagrangian
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_1a555e80aae544a7d6e8158f




                                                                               

open scoped BigOperators

universe u

section

variable {E : Type u} [AddCommMonoid E] [Module ℝ E]
variable {m : ℕ}

                                                                                               
                                                                            
                                                               
                                                                                               
                                                                                            
                                                                                          
                                                                                   

                                                                                      
                                   
                                                                                 
                                                                                          
            
                                                                                           
                                             

lemma recovered_0
    {X : Set E} {g : Fin m → E → ℝ} {xBar : E}
    (hxBar : xBar ∈ X) (hzero : ∀ i : Fin m, g i xBar = 0) :
    xBar ∈ dual_projected_subgradient_feasible_set X g := by
  first
  | exact _root_.constraint_eq_zero_mem_dual_projected_subgradient_feasible_set
  | exact _root_.constraint_eq_zero_mem_dual_projected_subgradient_feasible_set (X := X) (g := g) (xBar := xBar) (hxBar := hxBar) (hzero := hzero)
  | solve | apply _root_.constraint_eq_zero_mem_dual_projected_subgradient_feasible_set <;> assumption
  | solve | symm; apply _root_.constraint_eq_zero_mem_dual_projected_subgradient_feasible_set <;> assumption

#print axioms recovered_0

lemma recovered_1
    {f : E → ℝ} {g : Fin m → E → ℝ} {lamBar : Fin m → NNReal} {xBar : E}
    (hzero : ∀ i : Fin m, g i xBar = 0) :
    dual_projected_subgradient_lagrangian f g lamBar xBar = f xBar := by
  first
  | exact _root_.dual_projected_subgradient_lagrangian_eq_objective_of_constraint_eq_zero
  | exact _root_.dual_projected_subgradient_lagrangian_eq_objective_of_constraint_eq_zero (f := f) (g := g) (lamBar := lamBar) (xBar := xBar) (hzero := hzero)
  | solve | apply _root_.dual_projected_subgradient_lagrangian_eq_objective_of_constraint_eq_zero <;> assumption
  | solve | symm; apply _root_.dual_projected_subgradient_lagrangian_eq_objective_of_constraint_eq_zero <;> assumption

#print axioms recovered_1

lemma recovered_2
    {X : Set E} {f : E → ℝ} {g : Fin m → E → ℝ} {lamBar : Fin m → NNReal} {x : E}
    (hx : x ∈ dual_projected_subgradient_feasible_set X g) :
    dual_projected_subgradient_lagrangian f g lamBar x ≤ f x := by
  first
  | exact _root_.dual_projected_subgradient_lagrangian_le_objective_of_feasible
  | exact _root_.dual_projected_subgradient_lagrangian_le_objective_of_feasible (X := X) (f := f) (g := g) (lamBar := lamBar) (x := x) (hx := hx)
  | solve | apply _root_.dual_projected_subgradient_lagrangian_le_objective_of_feasible <;> assumption
  | solve | symm; apply _root_.dual_projected_subgradient_lagrangian_le_objective_of_feasible <;> assumption

#print axioms recovered_2

theorem recovered_3
    {X : Set E} {f : E → ℝ} {g : Fin m → E → ℝ} {lamBar : Fin m → NNReal} {xBar : E}
    (hxBar : xBar ∈ X)
    (hmin : IsMinOn (dual_projected_subgradient_lagrangian f g lamBar) X xBar)
    (hzero : ∀ i : Fin m, g i xBar = 0) :
    xBar ∈ dual_projected_subgradient_feasible_set X g ∧
      IsMinOn f (dual_projected_subgradient_feasible_set X g) xBar := by
  first
  | exact _root_.primal_optimality_of_lagrangian_isMinOn_of_constraint_eq_zero
  | exact _root_.primal_optimality_of_lagrangian_isMinOn_of_constraint_eq_zero (X := X) (f := f) (g := g) (lamBar := lamBar) (xBar := xBar) (hxBar := hxBar) (hmin := hmin) (hzero := hzero)
  | solve | apply _root_.primal_optimality_of_lagrangian_isMinOn_of_constraint_eq_zero <;> assumption
  | solve | symm; apply _root_.primal_optimality_of_lagrangian_isMinOn_of_constraint_eq_zero <;> assumption

#print axioms recovered_3
end



end Recovery_F_1a555e80aae544a7d6e8158f
