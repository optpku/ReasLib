import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Definition_2_8
import ReasLib.Analysis.Convex.InfimalConvolution
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_ad1a090b8aefa653508d488b



                                                                               

universe u

section

variable {E : Type u} [AddCommGroup E]

                                                                                        
                                                               

noncomputable def recovered_0 (h1 h2 : E → EReal) : E → EReal :=
  fun x ↦ ⨅ u : E, h1 u + h2 (x - u)

                                             

                                                                                            
                                                               
                                                                                           
               

example : @recovered_0 = (by first | exact @_root_.infimal_convolution | (apply _root_.infimal_convolution <;> assumption) | (intros; apply _root_.infimal_convolution <;> assumption)) := rfl
#print axioms recovered_0

lemma recovered_1 (h1 h2 : E → EReal) (x : E) :
    (h1 □ h2) x = ⨅ u : E, h1 u + h2 (x - u) := by
  first
  | exact _root_.infimal_convolution_apply
  | exact _root_.infimal_convolution_apply (h1 := h1) (h2 := h2) (x := x)
  | solve | apply _root_.infimal_convolution_apply <;> assumption
  | solve | symm; apply _root_.infimal_convolution_apply <;> assumption

#print axioms recovered_1
end



end Recovery_F_ad1a090b8aefa653508d488b
