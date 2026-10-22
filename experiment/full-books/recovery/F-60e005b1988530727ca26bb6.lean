import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap10.Lemma_10_10
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Definition_2_5
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Definition_2_6
import FirstOrderMethodsOptimization_Beck_2017.Chap05.Definition_5_1
import FirstOrderMethodsOptimization_Beck_2017.Chap06.Theorem_6_42
import FirstOrderMethodsOptimization_Beck_2017.Chap10.Definition_10_5
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_60e005b1988530727ca26bb6








                                                                               

universe u

open scoped Gradient

section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
variable {f g : E → EReal} {Lf : NNReal}
variable [IsProperExtendedRealFunction g] [Fact (LowerSemicontinuous g)]
  [Fact (is_convex_function g)]

  
                                                                                       
                                                                                               
                                                                           
  

                                                                                      
                                                                                                
                                                                                                 
                                                                                            
                                                                              
                                                             

theorem recovered_0
    (hf_smooth :
      is_l_smooth_on (fun x ↦ (f x).toReal) (interior (effective_domain f)) Lf)
    (L : PosReal) :
    LipschitzWith (2 * PosReal.toNNReal L + Lf) (G[L, f, g]) := by
  first
  | exact _root_.gradient_mapping_lipschitz
  | exact _root_.gradient_mapping_lipschitz (hf_smooth := hf_smooth) (L := L)
  | solve | apply _root_.gradient_mapping_lipschitz <;> assumption
  | solve | symm; apply _root_.gradient_mapping_lipschitz <;> assumption

#print axioms recovered_0

theorem recovered_1
    (L : PosReal)
    (hf_smooth :
      is_l_smooth_on (fun x ↦ (f x).toReal) (interior (effective_domain f))
        (PosReal.toNNReal L)) :
    LipschitzWith (3 * PosReal.toNNReal L) (G[L, f, g]) := by
  first
  | exact _root_.gradient_mapping_lipschitz_at_smoothness_constant
  | exact _root_.gradient_mapping_lipschitz_at_smoothness_constant (L := L) (hf_smooth := hf_smooth)
  | solve | apply _root_.gradient_mapping_lipschitz_at_smoothness_constant <;> assumption
  | solve | symm; apply _root_.gradient_mapping_lipschitz_at_smoothness_constant <;> assumption

#print axioms recovered_1
end



end Recovery_F_60e005b1988530727ca26bb6
