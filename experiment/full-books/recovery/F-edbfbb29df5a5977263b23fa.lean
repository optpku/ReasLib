import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap12.Lemma_12_0_1
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_edbfbb29df5a5977263b23fa



                                                                               

  
                                                                                     
                                                       
                                                                           
                                                                                  
                                                                            

                                                                                           
                                                                                                 
                                                                                         

                                                                       
                                                                                                
                                                           

theorem recovered_0 {x : ℝ} (hx : 0 < x) : Real.log (1 + x) < x := by
  have hpos : 0 < 1 + x := by positivity
  have hne : 1 + x ≠ 1 := by linarith
  simpa using Real.log_lt_sub_one_of_pos hpos hne
#print axioms recovered_0
alias «log_one_add_lt_self» := recovered_0



end Recovery_F_edbfbb29df5a5977263b23fa
