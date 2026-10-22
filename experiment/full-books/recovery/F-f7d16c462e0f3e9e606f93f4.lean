import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap05.Theorem_5_10
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Convex.Segment
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Analysis.InnerProductSpace.PiL2
import ReasLib.Analysis.Calculus.LineMap
import ReasLib.Analysis.Calculus.Taylor
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_f7d16c462e0f3e9e606f93f4








                                                                               

open scoped RealInnerProductSpace Gradient

noncomputable section

universe u

section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

  
                                                                                             
                                                                                                
                                                                                        
                                                                      
  

                                                                                               
                                                                                                 
                                                                                                 
                                                                            
omit [CompleteSpace E] in
                                                                                              
                                     

lemma recovered_0
    {U : Set E} {f : E → ℝ} {x y : E}
    (hf : ContDiffOn ℝ 2 f U) (hsegment : segment ℝ x y ⊆ U) :
    ContDiffOn ℝ 2 (fun t : ℝ ↦ f (AffineMap.lineMap x y t)) (Set.uIcc (0 : ℝ) 1) := by
  first
  | exact _root_.segmentPullbackContDiffOn
  | exact _root_.segmentPullbackContDiffOn (U := U) (f := f) (x := x) (y := y) (hf := hf) (hsegment := hsegment)
  | solve | apply _root_.segmentPullbackContDiffOn <;> assumption
  | solve | symm; apply _root_.segmentPullbackContDiffOn <;> assumption

#print axioms recovered_0

lemma recovered_1
    {U : Set E} {f : E → ℝ} {x y : E}
    (hU_open : IsOpen U) (hf : ContDiffOn ℝ 2 f U) (hsegment : segment ℝ x y ⊆ U) :
    derivWithin (fun t : ℝ ↦ f (AffineMap.lineMap x y t)) (Set.uIcc (0 : ℝ) 1) 0 =
      inner ℝ (∇ f x) (y - x) := by
  first
  | exact _root_.segmentPullbackDerivWithinZero
  | exact _root_.segmentPullbackDerivWithinZero (U := U) (f := f) (x := x) (y := y) (hU_open := hU_open) (hf := hf) (hsegment := hsegment)
  | solve | apply _root_.segmentPullbackDerivWithinZero <;> assumption
  | solve | symm; apply _root_.segmentPullbackDerivWithinZero <;> assumption

#print axioms recovered_1
omit [CompleteSpace E] in
                                                                                             

lemma recovered_2
    {x y : E} (t : ℝ) :
    iteratedDeriv 2 (AffineMap.lineMap x y : ℝ → E) t = 0 := by
  first
  | exact _root_.iteratedDerivTwoLineMap
  | exact _root_.iteratedDerivTwoLineMap (x := x) (y := y) (t := t)
  | solve | apply _root_.iteratedDerivTwoLineMap <;> assumption
  | solve | symm; apply _root_.iteratedDerivTwoLineMap <;> assumption

#print axioms recovered_2
omit [CompleteSpace E] in
                                                                                         
                                                     

lemma recovered_3
    {U : Set E} {f : E → ℝ} {x y : E}
    (hU_open : IsOpen U) (hf : ContDiffOn ℝ 2 f U) (hsegment : segment ℝ x y ⊆ U)
    {t : ℝ} (ht : t ∈ Set.uIoo (0 : ℝ) 1) :
    iteratedDeriv 2 (fun s : ℝ ↦ f (AffineMap.lineMap x y s)) t =
      bilinearIteratedFDerivTwo ℝ f (AffineMap.lineMap x y t) (y - x) (y - x) := by
  first
  | exact _root_.segmentPullbackIteratedDerivTwo
  | exact _root_.segmentPullbackIteratedDerivTwo (U := U) (f := f) (x := x) (y := y) (hU_open := hU_open) (hf := hf) (hsegment := hsegment) (t := t) (ht := ht)
  | solve | apply _root_.segmentPullbackIteratedDerivTwo <;> assumption
  | solve | symm; apply _root_.segmentPullbackIteratedDerivTwo <;> assumption

#print axioms recovered_3

theorem recovered_4
    {U : Set E} {f : E → ℝ} {x y : E}
    (hU_open : IsOpen U) (hf : ContDiffOn ℝ 2 f U) (hsegment : segment ℝ x y ⊆ U) :
    ∃ ξ ∈ segment ℝ x y,
      f y = f x + inner ℝ (∇ f x) (y - x)
        + (1 / 2 : ℝ) * bilinearIteratedFDerivTwo ℝ f ξ (y - x) (y - x) := by
  first
  | exact _root_.linear_approximation_on_segment_with_lagrange_remainder
  | exact _root_.linear_approximation_on_segment_with_lagrange_remainder (U := U) (f := f) (x := x) (y := y) (hU_open := hU_open) (hf := hf) (hsegment := hsegment)
  | solve | apply _root_.linear_approximation_on_segment_with_lagrange_remainder <;> assumption
  | solve | symm; apply _root_.linear_approximation_on_segment_with_lagrange_remainder <;> assumption

#print axioms recovered_4
end

section

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin n)

                                                                                    
                                 
                                                                                            
                                                                                               
                                                                                          
                               

theorem recovered_5
    {U : Set E} {f : E → ℝ} {x y : E} {r : ℝ}
    (hU_open : IsOpen U) (hf : ContDiffOn ℝ 2 f U) (hball : Metric.ball x r ⊆ U)
    (hy : y ∈ Metric.ball x r) :
    ∃ ξ ∈ segment ℝ x y,
      f y = f x + inner ℝ (∇ f x) (y - x)
        + (1 / 2 : ℝ) * bilinearIteratedFDerivTwo ℝ f ξ (y - x) (y - x) := by
  first
  | exact _root_.linear_approximation_with_lagrange_remainder
  | exact _root_.linear_approximation_with_lagrange_remainder (U := U) (f := f) (x := x) (y := y) (r := r) (hU_open := hU_open) (hf := hf) (hball := hball) (hy := hy)
  | solve | apply _root_.linear_approximation_with_lagrange_remainder <;> assumption
  | solve | symm; apply _root_.linear_approximation_with_lagrange_remainder <;> assumption

#print axioms recovered_5
end


end


end Recovery_F_f7d16c462e0f3e9e606f93f4
