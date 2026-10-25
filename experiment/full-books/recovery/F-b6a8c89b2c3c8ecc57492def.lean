import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Definition_3_2
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Definition_3_1
import ReasLib.Analysis.Convex.Subdifferential
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_b6a8c89b2c3c8ecc57492def



                                                                               

universe u

section

variable {E : Type u} [AddCommGroup E] [Module ℝ E]

                                                                                               
                                                                                           
                                                                                                  
                                                                                                
                                                                 

                                                                                              
                                                                                     
                                                 

def recovered_0 (f : E → EReal) (x : E) : Set (Module.Dual ℝ E) :=
  is_subgradient_at f x


example : @recovered_0 = (by first | exact @_root_.subdifferential | (apply _root_.subdifferential <;> assumption) | (intros; apply _root_.subdifferential <;> assumption)) := rfl
#print axioms recovered_0
abbrev subdifferential (f : E → EReal) (x : E) : Set (Module.Dual ℝ E) :=
  is_subgradient_at f x


                                                                                                 
                                                              
                                                                                      

@[simp] lemma recovered_1 {f : E → EReal} {x : E} {g : Module.Dual ℝ E} :
    g ∈ ∂ f(x) ↔ is_subgradient_at f x g := by
  first
  | exact _root_.mem_subdifferential
  | exact _root_.mem_subdifferential (f := f) (x := x) (g := g)
  | solve | apply _root_.mem_subdifferential <;> assumption
  | solve | symm; apply _root_.mem_subdifferential <;> assumption

#print axioms recovered_1
alias «mem_subdifferential» := recovered_1

@[simp] theorem recovered_2
    {f : E → EReal} {x : E} (hx : x ∉ effective_domain f) :
    ∂ f(x) = ∅ := by
  first
  | exact _root_.subdifferential_eq_empty_of_not_mem_effective_domain
  | exact _root_.subdifferential_eq_empty_of_not_mem_effective_domain (f := f) (x := x) (hx := hx)
  | solve | apply _root_.subdifferential_eq_empty_of_not_mem_effective_domain <;> assumption
  | solve | symm; apply _root_.subdifferential_eq_empty_of_not_mem_effective_domain <;> assumption

#print axioms recovered_2
alias «subdifferential_eq_empty_of_not_mem_effective_domain» := recovered_2

lemma recovered_3
    {g₁ g₂ : Module.Dual ℝ E} {z : E} {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    ((a • g₁ + b • g₂) z) ≤ max (g₁ z) (g₂ z) := by
  simpa [smul_eq_mul] using (Convex.combo_le_max (g₁ z) (g₂ z) ha hb hab)
#print axioms recovered_3
alias «evalConvexCombo_le_max» := recovered_3

theorem recovered_4 (f : E → EReal) (x : E) :
    Convex ℝ (∂ f(x)) := by
  first
  | exact _root_.convex_subdifferential
  | exact _root_.convex_subdifferential (f := f) (x := x)
  | solve | apply _root_.convex_subdifferential <;> assumption
  | solve | symm; apply _root_.convex_subdifferential <;> assumption

#print axioms recovered_4
alias «convex_subdifferential» := recovered_4
end



end Recovery_F_b6a8c89b2c3c8ecc57492def
