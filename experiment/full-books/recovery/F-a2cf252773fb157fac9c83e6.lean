import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Corollary_2_1
import ReasLib.Topology.Semicontinuity.EReal
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_a2cf252773fb157fac9c83e6



                                                                               

universe u

variable {E : Type u} [TopologicalSpace E]

                                                                                  
                                                                             
                                                                                               
                                            

theorem recovered_0 {f : E → ℝ} (hf : Continuous f) :
    LowerSemicontinuous (fun x ↦ (f x : EReal)) := by
  first
  | exact _root_.continuous_real_isClosed
  | exact _root_.continuous_real_isClosed (f := f) (hf := hf)
  | solve | apply _root_.continuous_real_isClosed <;> assumption
  | solve | symm; apply _root_.continuous_real_isClosed <;> assumption

#print axioms recovered_0



end Recovery_F_a2cf252773fb157fac9c83e6
