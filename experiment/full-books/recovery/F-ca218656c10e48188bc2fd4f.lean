import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Definition_2_4
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Definition_2_1
import ReasLib.Analysis.Convex.EffectiveDomain
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_ca218656c10e48188bc2fd4f



                                                                               

open Filter
open scoped Topology

universe u

variable {E : Type u}

section

variable [TopologicalSpace E] (g : E → EReal)

                                                                                                 
                                                                                    
                         
#check (ContinuousOn g (effective_domain g))

end

section

variable [TopologicalSpace E] [FirstCountableTopology E] {g : E → EReal}

                                                                                              
                                                                                                  
                                                                                         
                                                                                                
                                                                                     

theorem recovered_0 :
    ContinuousOn g (effective_domain g) ↔
      ∀ x : ℕ → effective_domain g, ∀ xstar : effective_domain g,
        Tendsto (fun n ↦ (x n : E)) atTop (𝓝 (xstar : E)) →
          Tendsto (fun n ↦ g (x n : E)) atTop (𝓝 (g (xstar : E))) := by
  first
  | exact _root_.continuousOn_effective_domain_iff_subtype_seq_tendsto
  | solve | apply _root_.continuousOn_effective_domain_iff_subtype_seq_tendsto <;> assumption
  | solve | symm; apply _root_.continuousOn_effective_domain_iff_subtype_seq_tendsto <;> assumption

#print axioms recovered_0
end



end Recovery_F_ca218656c10e48188bc2fd4f
