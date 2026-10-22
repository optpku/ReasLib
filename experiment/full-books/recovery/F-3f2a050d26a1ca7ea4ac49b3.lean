import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Proposition_3_14
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Theorem_3_13
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Theorem_3_4
import ReasLib.Analysis.Convex.EuclideanSubdifferentialGradient
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_3f2a050d26a1ca7ea4ac49b3




                                                                               

open InnerProductSpace (toDual toDualMap)
open scoped Gradient

universe u

noncomputable section

section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

                                                                                                 
                                                                                                 
                                                                                                 
                    

                                                                                            
                                                                                                   
                                                                                           
                                                                                               
                                                            
                                                                                                
                                                                                            
                                             

theorem recovered_0
    {f : E → ℝ} (hf : ConvexOn ℝ Set.univ f) {x : E}
    (hdiff : DifferentiableAt ℝ f x) :
    euclideanSubdifferentialAt f x = {∇ f x} := by
  first
  | exact _root_.euclideanSubdifferentialAt_eq_singleton_gradient_of_differentiableAt
  | exact _root_.euclideanSubdifferentialAt_eq_singleton_gradient_of_differentiableAt (f := f) (hf := hf) (x := x) (hdiff := hdiff)
  | solve | apply _root_.euclideanSubdifferentialAt_eq_singleton_gradient_of_differentiableAt <;> assumption
  | solve | symm; apply _root_.euclideanSubdifferentialAt_eq_singleton_gradient_of_differentiableAt <;> assumption

#print axioms recovered_0

theorem recovered_1
    {f : E → ℝ} (hf : ConvexOn ℝ Set.univ f) {x g : E}
    (hsub : euclideanSubdifferentialAt f x = {g}) :
    DifferentiableAt ℝ f x ∧ g = ∇ f x := by
  first
  | exact _root_.Euclidean.differentiableAt_and_eq_gradient_of_singleton
  | exact _root_.Euclidean.differentiableAt_and_eq_gradient_of_singleton (f := f) (hf := hf) (x := x) (g := g) (hsub := hsub)
  | solve | apply _root_.Euclidean.differentiableAt_and_eq_gradient_of_singleton <;> assumption
  | solve | symm; apply _root_.Euclidean.differentiableAt_and_eq_gradient_of_singleton <;> assumption

#print axioms recovered_1

theorem recovered_2
    {f : E → ℝ} (hf : ConvexOn ℝ Set.univ f) {x : E} :
    euclideanSubdifferentialAt f x = {∇ f x} ↔ DifferentiableAt ℝ f x := by
  first
  | exact _root_.euclideanSubdifferentialAt_eq_singleton_gradient_iff_differentiableAt
  | exact _root_.euclideanSubdifferentialAt_eq_singleton_gradient_iff_differentiableAt (f := f) (hf := hf) (x := x)
  | solve | apply _root_.euclideanSubdifferentialAt_eq_singleton_gradient_iff_differentiableAt <;> assumption
  | solve | symm; apply _root_.euclideanSubdifferentialAt_eq_singleton_gradient_iff_differentiableAt <;> assumption

#print axioms recovered_2
end


end


end Recovery_F_3f2a050d26a1ca7ea4ac49b3
