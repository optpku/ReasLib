import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap08.Proposition_8_7
import FirstOrderMethodsOptimization_Beck_2017.Chap08.Assumption_8_34
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_de4f9021a9dadafd5ba69271




                                                                               

universe u v

open scoped ProbabilityTheory
open MeasureTheory

section

variable {Ω : Type v} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable [MeasurableSpace E] [BorelSpace E]
variable {f : E → ℝ} {x : ℕ → Ω → E} {g : ℕ → Ω → E}

                                                                                                   
                                                                 
                                                                                                
                                                                                                 
                     
                                                                                                
                                                                                                
                                                                                                  
                                                                                          

theorem recovered_0 (k : ℕ) :
    (∀ᵐ ω ∂μ,
      μ[g k | MeasurableSpace.comap (x k) inferInstance] ω ∈
        euclideanSubdifferentialAt f (x k ω)) ↔
      ∀ᵐ ω ∂μ,
        ∀ z : E,
          f z ≥
            f (x k ω) +
              inner ℝ
                (μ[g k | MeasurableSpace.comap (x k) inferInstance] ω)
                (z - x k ω) := by
  first
  | exact _root_.stochastic_projected_subgradient_unbiased_iff_ae_subgradient_inequality
  | exact _root_.stochastic_projected_subgradient_unbiased_iff_ae_subgradient_inequality (k := k)
  | solve | apply _root_.stochastic_projected_subgradient_unbiased_iff_ae_subgradient_inequality <;> assumption
  | solve | symm; apply _root_.stochastic_projected_subgradient_unbiased_iff_ae_subgradient_inequality <;> assumption

#print axioms recovered_0
end



end Recovery_F_de4f9021a9dadafd5ba69271
