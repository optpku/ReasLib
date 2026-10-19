import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap08.Assumption_8_34
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_8b6ef92bad66348e9b97d617




                                                                               

universe u v

open scoped ProbabilityTheory
open MeasureTheory

section

variable {Ω : Type v} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable [MeasurableSpace E] [BorelSpace E]

                                                                                              
                                                                                                   
                                                                                             
                                                                                                
                                                                                                    
                                                           

                                                                                                 
                                                                                                 
                                                                                                   
                                                                                              
                                                                                  
                 


instance recovered_1 {f : E → ℝ} {x : ℕ → Ω → E} {g : ℕ → Ω → E} :
    CoeOut (StochasticProjectedSubgradientOracle μ f x g) ℝ where
  coe h := h.L_tilde_f


#print axioms recovered_1
example {f : E → ℝ} {x : ℕ → Ω → E} {g : ℕ → Ω → E} (h : StochasticProjectedSubgradientOracle μ f x g) :
    (h : ℝ) = StochasticProjectedSubgradientOracle.bound h := rfl
end



end Recovery_F_8b6ef92bad66348e9b97d617
