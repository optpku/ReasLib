import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap08.Theorem_8_16
import ReasLib.Analysis.MetricSpace.Fejer
import ReasLib.Analysis.MetricSpace.Sequence
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_05c0de6e4e42fc865a142f4e



                                                                               

universe u

section

variable {α : Type u} [PseudoMetricSpace α]

                                                                                             
                                                                                        
                                                                                                
                                                                                           
           

                                                                                                
                                                                                                    
                                                                                                  
                                                                                                   
                          
                                                                                                
                    

lemma recovered_0
    {x : ℕ → α} {S : Set α} {y : α}
    (hFejer : ∀ z ∈ S, ∀ k : ℕ, dist (x (k + 1)) z ≤ dist (x k) z)
    (hyS : y ∈ S) :
    Antitone (fun k ↦ dist (x k) y) := by
                                                                                               
                                                             
  refine antitone_nat_of_succ_le ?_
  intro k
  exact hFejer y hyS k
#print axioms recovered_0
alias «dist_antitone_of_fejer_point» := recovered_0

lemma recovered_1
    {x : ℕ → α} {y : α}
    (hy : MapClusterPt y Filter.atTop x) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      Filter.Tendsto (fun n ↦ dist (x (ψ n)) y) Filter.atTop (nhds 0) := by
  first
  | exact _root_.subseq_dist_tendsto_zero_of_mapClusterPt
  | exact _root_.subseq_dist_tendsto_zero_of_mapClusterPt (x := x) (y := y) (hy := hy)
  | solve | apply _root_.subseq_dist_tendsto_zero_of_mapClusterPt <;> assumption
  | solve | symm; apply _root_.subseq_dist_tendsto_zero_of_mapClusterPt <;> assumption

#print axioms recovered_1
alias «subseq_dist_tendsto_zero_of_mapClusterPt» := recovered_1

lemma recovered_2
    {x : ℕ → α} {y : α}
    (hAnti : Antitone (fun k ↦ dist (x k) y))
    (hSubseq : ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      Filter.Tendsto (fun n ↦ dist (x (ψ n)) y) Filter.atTop (nhds 0)) :
    Filter.Tendsto x Filter.atTop (nhds y) := by
  first
  | exact _root_.tendsto_of_antitone_dist_subseq_tendsto_zero
  | exact _root_.tendsto_of_antitone_dist_subseq_tendsto_zero (x := x) (y := y) (hAnti := hAnti) (hSubseq := hSubseq)
  | solve | apply _root_.tendsto_of_antitone_dist_subseq_tendsto_zero <;> assumption
  | solve | symm; apply _root_.tendsto_of_antitone_dist_subseq_tendsto_zero <;> assumption

#print axioms recovered_2
alias «tendsto_of_antitone_dist_subseq_tendsto_zero» := recovered_2

theorem recovered_3
    {x : ℕ → α} {S : Set α}
    (hFejer : ∀ y ∈ S, ∀ k : ℕ, dist (x (k + 1)) y ≤ dist (x k) y)
    (hlimitPoints_subset : {y : α | MapClusterPt y Filter.atTop x} ⊆ S)
    (hlimitPoint : ∃ y : α, MapClusterPt y Filter.atTop x) :
    ∃ y : α, MapClusterPt y Filter.atTop x ∧ Filter.Tendsto x Filter.atTop (nhds y) := by
  first
  | exact _root_.tendsto_to_limitPoint_of_isFejerMonotoneWithRespectTo
  | exact _root_.tendsto_to_limitPoint_of_isFejerMonotoneWithRespectTo (x := x) (S := S) (hFejer := hFejer) (hlimitPoints_subset := hlimitPoints_subset) (hlimitPoint := hlimitPoint)
  | solve | apply _root_.tendsto_to_limitPoint_of_isFejerMonotoneWithRespectTo <;> assumption
  | solve | symm; apply _root_.tendsto_to_limitPoint_of_isFejerMonotoneWithRespectTo <;> assumption

#print axioms recovered_3
alias «tendsto_to_limitPoint_of_isFejerMonotoneWithRespectTo» := recovered_3
end



end Recovery_F_05c0de6e4e42fc865a142f4e
