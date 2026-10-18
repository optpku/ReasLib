import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap09.Lemma_9_3
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_e4b7f66b44aa8bc107ae2371




                                                                               

noncomputable section

open scoped Gradient

universe u

section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {ω : E → EReal} {a b c : E}

                                                                                               
                                                                                                
                                                                                               
                                                                                                   
                                    

                                                                                       
                                                                                             
                                                                   
                                                                                           
                                                          
                                                          

theorem recovered_0
    {ωa ωb : E}
    (ha : HasGradientAt (fun x ↦ (ω x).toReal) ωa a)
    (hb : HasGradientAt (fun x ↦ (ω x).toReal) ωb b) :
    inner ℝ (ωb - ωa) (c - a) =
      B[ω] c a + B[ω] a b - B[ω] c b := by
  first
  | exact _root_.bregman_three_point_identity
  | exact _root_.bregman_three_point_identity (ωa := ωa) (ωb := ωb) (ha := ha) (hb := hb)
  | solve | apply _root_.bregman_three_point_identity <;> assumption

#print axioms recovered_0
end


end


end Recovery_F_e4b7f66b44aa8bc107ae2371
