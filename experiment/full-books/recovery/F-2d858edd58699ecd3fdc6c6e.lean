import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap08.Lemma_8_26
import ReasLib.Analysis.SumIntegralComparisons
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_2d858edd58699ecd3fdc6c6e



                                                                               

open scoped Interval

section

                                                                                              
                                                                                                
                                                                                               

                                                                                            
                                                                                                 
                                                                                       
                                                                                                
                                                                                      
                                                                                  

theorem recovered_0
    (f : ℝ → ℝ) (a b : ℤ) (hab : a ≤ b)
    (h_cont : ContinuousOn f (Set.Icc (((a - 1 : ℤ) : ℝ)) (((b + 1 : ℤ) : ℝ))))
    (h_anti : AntitoneOn f (Set.Icc (((a - 1 : ℤ) : ℝ)) (((b + 1 : ℤ) : ℝ)))) :
    ((∫ t in (a : ℝ)..(((b + 1 : ℤ) : ℝ)), f t) ≤
      Finset.sum (Finset.Icc a b) (fun k ↦ f (k : ℝ))) ∧
      (Finset.sum (Finset.Icc a b) (fun k ↦ f (k : ℝ)) ≤
        ∫ t in (((a - 1 : ℤ) : ℝ))..(b : ℝ), f t) := by
  first
  | exact _root_.sum_integer_samples_bounds_intervalIntegrals_of_antitoneOn
  | exact _root_.sum_integer_samples_bounds_intervalIntegrals_of_antitoneOn (f := f) (a := a) (b := b) (hab := hab) (h_cont := h_cont) (h_anti := h_anti)
  | solve | apply _root_.sum_integer_samples_bounds_intervalIntegrals_of_antitoneOn <;> assumption
  | solve | symm; apply _root_.sum_integer_samples_bounds_intervalIntegrals_of_antitoneOn <;> assumption

#print axioms recovered_0
end



end Recovery_F_2d858edd58699ecd3fdc6c6e
