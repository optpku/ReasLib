import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_0_4
import FirstOrderMethodsOptimization_Beck_2017.Chap12.Proposition_12_0_2
import ReasLib.Analysis.PSeries
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_7c1826957f6e742c5cf1de4c




                                                                               

open scoped BigOperators
open Bornology

                                                                                     
                                                                                            
                                                                                         
                                                            
                                                                              
                                                                                 

                                                                         

theorem recovered_0 :
    IsBounded
      (Set.range (fun m : ℕ ↦ ∑ n ∈ Finset.range m, 1 / ((n + 1 : ℕ) : ℝ) ^ (2 : ℕ))) := by
  first
  | exact _root_.one_div_nat_sq_partialSums_isBounded
  | solve | apply _root_.one_div_nat_sq_partialSums_isBounded <;> assumption
  | solve | symm; apply _root_.one_div_nat_sq_partialSums_isBounded <;> assumption

#print axioms recovered_0



end Recovery_F_7c1826957f6e742c5cf1de4c
