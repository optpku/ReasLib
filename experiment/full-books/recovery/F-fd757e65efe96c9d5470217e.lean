import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap11.Definition_11_14
import FirstOrderMethodsOptimization_Beck_2017.Chap01.Definition_1_37
import FirstOrderMethodsOptimization_Beck_2017.Chap11.Definition_11_4
import Mathlib.Probability.Independence.Kernel.IndepFun
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_fd757e65efe96c9d5470217e





                                                                               

noncomputable section

universe u v

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory ENNReal BigOperators Gradient

section

variable {ι : Type u} {Ei : ι → Type v}
variable [∀ i, NormedAddCommGroup (Ei i)] [∀ i, NormedSpace ℝ (Ei i)]

                                                                                           

def recovered_0 (sampled_block : ℕ → ι) (k : ℕ) : Fin k → ι :=
  fun t ↦ sampled_block t

                                                                                                  
                                                      
                                                                                           
         

example : @recovered_0 = (by first | exact @_root_.randomized_block_history | (apply _root_.randomized_block_history <;> assumption) | (intros; apply _root_.randomized_block_history <;> assumption)) := rfl
#print axioms recovered_0

@[simp] theorem recovered_1
    (sampled_block : ℕ → ι) (k : ℕ) (t : Fin k) :
    randomized_block_history sampled_block k t = sampled_block t := by
  first
  | exact _root_.randomized_block_history_apply
  | exact _root_.randomized_block_history_apply (sampled_block := sampled_block) (k := k) (t := t)
  | solve | apply _root_.randomized_block_history_apply <;> assumption
  | solve | symm; apply _root_.randomized_block_history_apply <;> assumption

#print axioms recovered_1
section

variable {Ω : Type v} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
variable {sampled_block : ℕ → Ω → ι}

                                                                                             
                            

def recovered_2 (n : ℕ) :
    ((i : (Finset.range n : Finset ℕ)) → ι) → (Fin n → ι) :=
  fun x t ↦ x ⟨t, Finset.mem_range.mpr t.2⟩

                                                                                            
              

example : @recovered_2 = (by first | exact @_root_.historyFromRangeTuple | (apply _root_.historyFromRangeTuple <;> assumption) | (intros; apply _root_.historyFromRangeTuple <;> assumption)) := rfl
#print axioms recovered_2

def recovered_3 (n : ℕ) :
    ((i : ({n} : Finset ℕ)) → ι) → ι :=
  fun x ↦ x ⟨n, Finset.mem_singleton_self n⟩


example : @recovered_3 = (by first | exact @_root_.currentFromSingletonTuple | (apply _root_.currentFromSingletonTuple <;> assumption) | (intros; apply _root_.currentFromSingletonTuple <;> assumption)) := rfl
#print axioms recovered_3
section

omit [IsProbabilityMeasure μ] [DiscreteMeasurableSpace ι]

                                                                                                   
               

lemma recovered_4
    (n : ℕ)
    (h_sampled_block_meas : ∀ k, Measurable (sampled_block k))
    (h_sampled_block_indep : iIndepFun sampled_block μ) :
    IndepFun
      (fun ω ↦ randomized_block_history (fun m ↦ sampled_block m ω) n)
      (sampled_block n)
      μ := by
  first
  | exact _root_.randomizedBlockHistoryIndepCurrent
  | exact _root_.randomizedBlockHistoryIndepCurrent (n := n) (h_sampled_block_meas := h_sampled_block_meas) (h_sampled_block_indep := h_sampled_block_indep)
  | solve | apply _root_.randomizedBlockHistoryIndepCurrent <;> assumption
  | solve | symm; apply _root_.randomizedBlockHistoryIndepCurrent <;> assumption

#print axioms recovered_4
end

                                                                                                
                                                                             

lemma recovered_5
    [Fintype ι]
    (n : ℕ)
    (φ : ι → ℝ)
    (h_sampled_block_meas : ∀ k, Measurable (sampled_block k))
    (h_sampled_block_uniform :
      ∀ k (i : ι), μ ((sampled_block k) ⁻¹' {i}) = 1 / (Fintype.card ι : ℝ≥0∞)) :
    MeasureTheory.integral (μ.map (sampled_block n)) φ =
      ((Fintype.card ι : ℝ)⁻¹) * (∑ i, φ i) := by
  first
  | exact _root_.sampledBlockMarginalIntegral_eq_average
  | exact _root_.sampledBlockMarginalIntegral_eq_average (n := n) (φ := φ) (h_sampled_block_meas := h_sampled_block_meas) (h_sampled_block_uniform := h_sampled_block_uniform)
  | solve | apply _root_.sampledBlockMarginalIntegral_eq_average <;> assumption
  | solve | symm; apply _root_.sampledBlockMarginalIntegral_eq_average <;> assumption

#print axioms recovered_5
section

omit [DiscreteMeasurableSpace ι]

                                                                                             
                                                               

theorem recovered_6
    (n : ℕ)
    (h_sampled_block_meas : ∀ k, Measurable (sampled_block k))
    (h_sampled_block_indep : iIndepFun sampled_block μ) :
    μ.map
        (fun ω ↦
          (randomized_block_history (fun m ↦ sampled_block m ω) n, sampled_block n ω)) =
      (μ.map (fun ω ↦ randomized_block_history (fun m ↦ sampled_block m ω) n)).prod
        (μ.map (sampled_block n)) := by
  first
  | exact _root_.randomized_block_history_current_block_jointlaw
  | exact _root_.randomized_block_history_current_block_jointlaw (n := n) (h_sampled_block_meas := h_sampled_block_meas) (h_sampled_block_indep := h_sampled_block_indep)
  | solve | apply _root_.randomized_block_history_current_block_jointlaw <;> assumption
  | solve | symm; apply _root_.randomized_block_history_current_block_jointlaw <;> assumption

#print axioms recovered_6
end

                                                                                                  
                                               

theorem recovered_7
    [Fintype ι]
    (n : ℕ)
    (ψ : (Fin n → ι) → ι → ℝ)
    (h_sampled_block_meas : ∀ k, Measurable (sampled_block k))
    (h_sampled_block_indep : iIndepFun sampled_block μ)
    (h_sampled_block_uniform :
      ∀ k (i : ι), μ ((sampled_block k) ⁻¹' {i}) = 1 / (Fintype.card ι : ℝ≥0∞)) :
    μ[fun ω ↦ ψ (randomized_block_history (fun m ↦ sampled_block m ω) n) (sampled_block n ω)] =
      μ[fun ω ↦ ((Fintype.card ι : ℝ)⁻¹) *
        (∑ i, ψ (randomized_block_history (fun m ↦ sampled_block m ω) n) i)] := by
  first
  | exact _root_.randomized_block_history_current_block_average
  | exact _root_.randomized_block_history_current_block_average (n := n) (ψ := ψ) (h_sampled_block_meas := h_sampled_block_meas) (h_sampled_block_indep := h_sampled_block_indep) (h_sampled_block_uniform := h_sampled_block_uniform)
  | solve | apply _root_.randomized_block_history_current_block_average <;> assumption
  | solve | symm; apply _root_.randomized_block_history_current_block_average <;> assumption

#print axioms recovered_7

theorem recovered_8
    [Finite ι]
    (k : ℕ) (ψ : (Fin k → ι) → ℝ)
    (h_sampled_block_meas : ∀ n, Measurable (sampled_block n)) :
    Integrable (fun ω ↦ ψ (randomized_block_history (fun n ↦ sampled_block n ω) k)) μ := by
  first
  | exact _root_.randomized_block_history_observable_integrable
  | exact _root_.randomized_block_history_observable_integrable (k := k) (ψ := ψ) (h_sampled_block_meas := h_sampled_block_meas)
  | solve | apply _root_.randomized_block_history_observable_integrable <;> assumption
  | solve | symm; apply _root_.randomized_block_history_observable_integrable <;> assumption

#print axioms recovered_8
end

variable [Fintype ι]



open scoped _root_.RBPG

                                                                                 
                                                                       
                                                                             

theorem recovered_9
    (L : ι → PosReal) (x : (i : ι) → Ei i) :
    ‖x‖_[L] = √(∑ i, (L i : ℝ) * ‖x i‖ ^ (2 : ℕ)) := by
  first
  | exact _root_.randomized_block_weighted_norm_def
  | exact _root_.randomized_block_weighted_norm_def (L := L) (x := x)
  | solve | apply _root_.randomized_block_weighted_norm_def <;> assumption
  | solve | symm; apply _root_.randomized_block_weighted_norm_def <;> assumption

#print axioms recovered_9

theorem recovered_10
    (L : ι → PosReal) (x : (i : ι) → Ei i) :
    ‖x‖_[L,*] = √(∑ i, ((L i : ℝ)⁻¹) * ‖x i‖ ^ (2 : ℕ)) := by
  first
  | exact _root_.randomized_block_weighted_dual_norm_def
  | exact _root_.randomized_block_weighted_dual_norm_def (L := L) (x := x)
  | solve | apply _root_.randomized_block_weighted_dual_norm_def <;> assumption
  | solve | symm; apply _root_.randomized_block_weighted_dual_norm_def <;> assumption

#print axioms recovered_10
end

section

variable {ι : Type u} {Ei : ι → Type v}
variable [Fintype ι]
variable [∀ i, NormedAddCommGroup (Ei i)] [∀ i, InnerProductSpace ℝ (Ei i)]
variable [∀ i, ProperSpace (Ei i)]

variable {f : ((i : ι) → Ei i) → EReal} {g : (i : ι) → Ei i → EReal}
variable {block_gradient : (i : ι) → ((j : ι) → Ei j) → Ei i}
variable {XStar : Set ((i : ι) → Ei i)} {FOpt : ℝ}
variable {Li : (i : ι) → PosReal}

                                                                                        
                                                                                             
                                                                                            
               
                                     

                       
                                                                                        
                    
                                                                      
                                          

                                                                                                 
                                                                                 

                                                                                        
                                             

abbrev recovered_11
    (h : IsBlockProximalGradientProblem f g block_gradient XStar FOpt Li)
    (x : (i : ι) → Ei i) : (i : ι) → Ei i :=
  fun i ↦ G[Li i; h] x i

                                                                                                
                                                        

example : @recovered_11 = (by first | exact @_root_.randomized_block_gradient_mapping | (apply _root_.randomized_block_gradient_mapping <;> assumption) | (intros; apply _root_.randomized_block_gradient_mapping <;> assumption)) := rfl
#print axioms recovered_11
set_option quotPrecheck false in

                                                                       
set_option quotPrecheck false in

open scoped _root_.RBPG

                                                                                                 
                  

@[simp] theorem recovered_12
    (h : IsBlockProximalGradientProblem f g block_gradient XStar FOpt Li)
    (x : (i : ι) → Ei i) (i : ι) :
    (recovered_11 h x) i = G[Li i; h] x i := by
  first
  | exact _root_.randomized_block_gradient_mapping_apply
  | exact _root_.randomized_block_gradient_mapping_apply (h := h) (x := x) (i := i)
  | solve | apply _root_.randomized_block_gradient_mapping_apply <;> assumption
  | solve | symm; apply _root_.randomized_block_gradient_mapping_apply <;> assumption

#print axioms recovered_12

@[simp] theorem recovered_13
    (h : IsBlockProximalGradientProblem f g block_gradient XStar FOpt Li)
    (x : (i : ι) → Ei i) (i : ι) :
    (recovered_11 h x) i = (Li i : ℝ) • (x i - h.prox_point (Li i) i x) := by
  first
  | exact _root_.randomized_block_gradient_mapping_apply_def
  | exact _root_.randomized_block_gradient_mapping_apply_def (h := h) (x := x) (i := i)
  | solve | apply _root_.randomized_block_gradient_mapping_apply_def <;> assumption
  | solve | symm; apply _root_.randomized_block_gradient_mapping_apply_def <;> assumption

#print axioms recovered_13
end


end


end Recovery_F_fd757e65efe96c9d5470217e
