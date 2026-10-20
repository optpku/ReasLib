import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap09.Definition_9_4
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Definition_2_5
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Definition_2_6
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Theorem_3_1
import FirstOrderMethodsOptimization_Beck_2017.Chap08.Assumption_8_12
import ReasLib.Analysis.Optimization.CompositeProblem
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_bd7bd3e2de81c59a65fe23f5






                                                                               

universe u

section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

                                                                                                
                                                                                    
                                                                            
                                                                                               
                                                                                            
                                                                                        
                                                                                                 
                                                                

                                                                                               
                                                                                          
                                                 



instance recovered_2
    {f g : E → EReal} {XStar : Set E} {FOpt : ℝ}
    [h : IsCompositeConvexMinimizationProblem f g XStar FOpt] :
    Fact (XStar.Nonempty ∧ IsGLB (Set.range (fun x ↦ f x + g x)) (FOpt : EReal)) where
  out := ⟨h.optimal_set_nonempty, h.optimal_value_isGLB⟩

                                                                                            
                                 

example : @recovered_2 = (by first | exact @_root_.instFactCompositeOptimalSetNonemptyAndOptimalValueIsGLB | (apply _root_.instFactCompositeOptimalSetNonemptyAndOptimalValueIsGLB <;> assumption) | (intros; apply _root_.instFactCompositeOptimalSetNonemptyAndOptimalValueIsGLB <;> assumption)) := rfl
#print axioms recovered_2

def IsCompositeMirrorDescentProblem.recovered_3
    {f g : E → EReal} {XStar : Set E} {FOpt Lf : ℝ}
    (h : IsCompositeMirrorDescentProblem f g XStar FOpt Lf) :
    SubgradientNormBoundOn f (effective_domain g) :=
  { L_f := Lf
    L_f_pos := h.Lf_pos
    norm_le := h.subgradient_norm_le }

                                                                                                
                                                                                       

example : @IsCompositeMirrorDescentProblem.recovered_3 = (by first | exact @_root_.IsCompositeMirrorDescentProblem.subgradientNormBoundOn | (apply _root_.IsCompositeMirrorDescentProblem.subgradientNormBoundOn <;> assumption) | (intros; apply _root_.IsCompositeMirrorDescentProblem.subgradientNormBoundOn <;> assumption)) := rfl
#print axioms IsCompositeMirrorDescentProblem.recovered_3

instance recovered_4
    {f g : E → EReal} {XStar : Set E} {FOpt Lf : ℝ}
    [h : IsCompositeMirrorDescentProblem f g XStar FOpt Lf] :
    Fact (XStar.Nonempty ∧ IsGLB (Set.range (fun x ↦ f x + g x)) (FOpt : EReal) ∧ 0 < Lf) where
  out := ⟨h.optimal_set_nonempty, h.optimal_value_isGLB, h.Lf_pos⟩


example : @recovered_4 = (by first | exact @_root_.instFactCompositeOptimalSetNonemptyOptimalValueIsGLBAndLfPos | (apply _root_.instFactCompositeOptimalSetNonemptyOptimalValueIsGLBAndLfPos <;> assumption) | (intros; apply _root_.instFactCompositeOptimalSetNonemptyOptimalValueIsGLBAndLfPos <;> assumption)) := rfl
#print axioms recovered_4
end



end Recovery_F_bd7bd3e2de81c59a65fe23f5
