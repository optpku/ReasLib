import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Theorem_3_20
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Tactic.Recall
import ReasLib.Analysis.Calculus.ChainRule
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_388231cda457a971dc861b05





                                                                               

section

open Set

  
                                                                                              
                                                                                            
                                                                                                 
                                                                 
  
recall HasDerivAt.comp_hasDerivWithinAt
recall HasDerivWithinAt.derivWithin
recall uniqueDiffWithinAt_Ici

                                                                                         

theorem recovered_0 {f g : ℝ → ℝ} {a f' g' : ℝ}
    (hf : HasDerivWithinAt f f' (Ici a) a) (hg : HasDerivAt g g' (f a)) :
    derivWithin (g ∘ f) (Ici a) a = g' * f' := by
  first
  | exact _root_.ReasLib.derivWithin_comp_right_endpoint
  | exact _root_.ReasLib.derivWithin_comp_right_endpoint (f := f) (g := g) (a := a) (f' := f') (g' := g') (hf := hf) (hg := hg)
  | solve | apply _root_.ReasLib.derivWithin_comp_right_endpoint <;> assumption
  | solve | symm; apply _root_.ReasLib.derivWithin_comp_right_endpoint <;> assumption

#print axioms recovered_0
end



end Recovery_F_388231cda457a971dc861b05
