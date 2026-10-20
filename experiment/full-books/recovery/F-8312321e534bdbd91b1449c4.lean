import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap08.Assumption_8_41
import ReasLib.Analysis.Optimization.ConvexProgram
import ReasLib.Analysis.Optimization.FeasibleSet
import ReasLib.Analysis.Optimization.Lagrangian
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_8312321e534bdbd91b1449c4



                                                                               

open scoped BigOperators

universe u

section

variable {E : Type u} [AddCommMonoid E] [Module ℝ E]

                                                                                      
                                                                                        
                                                                                             
                                                                                           
                                                                                              
                                                   

                                                                                               
                                                                                              
                         

def recovered_0 {m : ℕ}
    (X : Set E) (g : Fin m → E → ℝ) : Set E :=
  {x | x ∈ X ∧ ∀ i : Fin m, g i x ≤ 0}

                                                                                        
                                                                               
                                                                                          
                                                      

example : @recovered_0 = (by first | exact @_root_.dual_projected_subgradient_feasible_set | (apply _root_.dual_projected_subgradient_feasible_set <;> assumption) | (intros; apply _root_.dual_projected_subgradient_feasible_set <;> assumption)) := rfl
#print axioms recovered_0

@[simp] theorem recovered_1 {m : ℕ}
    {X : Set E} {g : Fin m → E → ℝ} {x : E} :
    x ∈ dual_projected_subgradient_feasible_set X g ↔ x ∈ X ∧ ∀ i : Fin m, g i x ≤ 0 := by
  first
  | exact _root_.mem_dual_projected_subgradient_feasible_set
  | exact _root_.mem_dual_projected_subgradient_feasible_set (m := m) (X := X) (g := g) (x := x)
  | solve | apply _root_.mem_dual_projected_subgradient_feasible_set <;> assumption
  | solve | symm; apply _root_.mem_dual_projected_subgradient_feasible_set <;> assumption

#print axioms recovered_1

def recovered_2 {m : ℕ}
    (f : E → ℝ) (g : Fin m → E → ℝ) (lam : Fin m → NNReal) : E → ℝ :=
  fun x ↦ f x + ∑ i, (lam i : ℝ) * g i x

                                                                                         
                                                                                         
           
                                                                           
                              

example : @recovered_2 = (by first | exact @_root_.dual_projected_subgradient_lagrangian | (apply _root_.dual_projected_subgradient_lagrangian <;> assumption) | (intros; apply _root_.dual_projected_subgradient_lagrangian <;> assumption)) := rfl
#print axioms recovered_2

@[simp] theorem recovered_3 {m : ℕ}
    (f : E → ℝ) (g : Fin m → E → ℝ) (lam : Fin m → NNReal) (x : E) :
    dual_projected_subgradient_lagrangian f g lam x =
      f x + ∑ i, (lam i : ℝ) * g i x := by
  first
  | exact _root_.dual_projected_subgradient_lagrangian_apply
  | exact _root_.dual_projected_subgradient_lagrangian_apply (m := m) (f := f) (g := g) (lam := lam) (x := x)
  | solve | apply _root_.dual_projected_subgradient_lagrangian_apply <;> assumption
  | solve | symm; apply _root_.dual_projected_subgradient_lagrangian_apply <;> assumption

#print axioms recovered_3


instance recovered_5
    {m : ℕ} {X XStar : Set E} {f : E → ℝ} {g : Fin m → E → ℝ} {fOpt : ℝ}
    [h : IsDualProjectedSubgradientProblem X XStar f g fOpt] :
    Fact
      (XStar.Nonempty ∧
        IsGLB (f '' dual_projected_subgradient_feasible_set X g) fOpt) where
  out := ⟨h.optimal_set_nonempty, h.optimal_value_isGLB⟩


example : @recovered_5 = (by first | exact @_root_.instFactDualProjectedSubgradientOptimalSetNonemptyAndOptimalValueIsGLB | (apply _root_.instFactDualProjectedSubgradientOptimalSetNonemptyAndOptimalValueIsGLB <;> assumption) | (intros; apply _root_.instFactDualProjectedSubgradientOptimalSetNonemptyAndOptimalValueIsGLB <;> assumption)) := rfl
#print axioms recovered_5
end



end Recovery_F_8312321e534bdbd91b1449c4
