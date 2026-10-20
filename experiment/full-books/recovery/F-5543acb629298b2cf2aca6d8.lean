import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Definition_3_1
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Definition_2_1
import ReasLib.Analysis.Convex.Subgradient
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_5543acb629298b2cf2aca6d8



                                                                               

universe u

section

variable {E : Type u} [AddCommGroup E] [Module ℝ E]

                                                                                          
                                                                                                
                                                                                               

                                                                           
                                                                           
                                                                      

def recovered_0 (f : E → EReal) (x : E) (g : Module.Dual ℝ E) : Prop :=
  x ∈ effective_domain f ∧ ∀ y : E, f y ≥ f x + (g (y - x) : EReal)

                                                                                                 
                                                                                             
                                                   
                                                                                                  
                                             

example : @recovered_0 = (by first | exact @_root_.is_subgradient_at | (apply _root_.is_subgradient_at <;> assumption) | (intros; apply _root_.is_subgradient_at <;> assumption)) := rfl
#print axioms recovered_0

theorem recovered_1
    (f : E → EReal) (x : E) (g : Module.Dual ℝ E) :
    is_subgradient_at f x g ↔
      x ∈ effective_domain f ∧
        ∀ y ∈ effective_domain f, f y ≥ f x + (g (y - x) : EReal) := by
  first
  | exact _root_.is_subgradient_at_iff_forall_mem_effective_domain
  | exact _root_.is_subgradient_at_iff_forall_mem_effective_domain (f := f) (x := x) (g := g)
  | solve | apply _root_.is_subgradient_at_iff_forall_mem_effective_domain <;> assumption
  | solve | symm; apply _root_.is_subgradient_at_iff_forall_mem_effective_domain <;> assumption

#print axioms recovered_1

theorem recovered_2 (f : E → ℝ) (x : E) (g : Module.Dual ℝ E) :
    is_subgradient_at (fun y ↦ (f y : EReal)) x g ↔ ∀ y : E, f y ≥ f x + g (y - x) := by
  first
  | exact _root_.is_subgradient_at_coe_iff
  | exact _root_.is_subgradient_at_coe_iff (f := f) (x := x) (g := g)
  | solve | apply _root_.is_subgradient_at_coe_iff <;> assumption
  | solve | symm; apply _root_.is_subgradient_at_coe_iff <;> assumption

#print axioms recovered_2
end



end Recovery_F_5543acb629298b2cf2aca6d8
