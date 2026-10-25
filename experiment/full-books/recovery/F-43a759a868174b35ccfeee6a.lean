import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap08.Definition_8_17
import ReasLib.Analysis.Optimization.FeasibleSet
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_43a759a868174b35ccfeee6a



                                                                               

universe u v

section

variable {E : Type u} {m : ℕ}

                                                                                              
                                                                                                
                                                                                               
                                                                                                

                                                                                         
                                                                                           
               

def recovered_0
    (X : Set E) (g : E → Fin m → ℝ) : Set E :=
  {x | x ∈ X ∧ ∀ i : Fin m, g x i ≤ 0}

                                                                                               
                                                                          
                                             
                                                                                          
                            

theorem recovered_owner_equation_0 (X : Set E) (g : E → Fin m → ℝ) : recovered_0 (X := X) (g := g) = (_root_.dual_projected_subgradient_feasible_set X (fun i x => g x i)) := by rfl
#print axioms recovered_owner_equation_0
#print axioms recovered_0
abbrev inequality_constrained_primal_feasible_set
    (X : Set E) (g : E → Fin m → ℝ) : Set E :=
  {x | x ∈ X ∧ ∀ i : Fin m, g x i ≤ 0}

                                                                                               
                                                                          
                                             
                                                                                          
                            

@[simp] theorem recovered_1
    {X : Set E} {g : E → Fin m → ℝ} {x : E} :
    x ∈ inequality_constrained_primal_feasible_set X g ↔
      x ∈ X ∧ ∀ i : Fin m, g x i ≤ 0 := by
                                                                                          
  rfl
#print axioms recovered_1
alias «mem_inequality_constrained_primal_feasible_set» := recovered_1
section

variable {α : Type v} [Preorder α]

                                                                                              
                                                                                           
                     
                                                                     
                                                                                          
                                                               

theorem recovered_2
    {f : E → α} {X : Set E} {g : E → Fin m → ℝ} {x : E} :
    x ∈ inequality_constrained_primal_feasible_set X g ∧
      IsMinOn f (inequality_constrained_primal_feasible_set X g) x ↔
      x ∈ X ∧
        (∀ i : Fin m, g x i ≤ 0) ∧
        ∀ y, y ∈ X → (∀ i : Fin m, g y i ≤ 0) → f x ≤ f y := by
                                                                                          
                                                                                        
  constructor
  · rintro ⟨hx, hmin⟩
    rcases (mem_inequality_constrained_primal_feasible_set.mp hx) with ⟨hxX, hxg⟩
    rw [isMinOn_iff] at hmin
    refine ⟨hxX, hxg, ?_⟩
                                                                                                 
    intro y hyX hyg
    exact hmin y <| mem_inequality_constrained_primal_feasible_set.mpr ⟨hyX, hyg⟩
  · rintro ⟨hxX, hxg, hmin⟩
    refine ⟨mem_inequality_constrained_primal_feasible_set.mpr ⟨hxX, hxg⟩, ?_⟩
    rw [isMinOn_iff]
                                                                                             
    intro y hy
    rcases (mem_inequality_constrained_primal_feasible_set.mp hy) with ⟨hyX, hyg⟩
    exact hmin y hyX hyg
#print axioms recovered_2
alias «isMinOn_inequality_constrained_primal_feasible_set_iff» := recovered_2
end

end



end Recovery_F_43a759a868174b35ccfeee6a
