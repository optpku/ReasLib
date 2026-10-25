import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Theorem_3_4
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Definition_2_7
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Theorem_3_3
import ReasLib.Analysis.Convex.EuclideanSubdifferential
import ReasLib.Analysis.Convex.StrongDualSubdifferential
import ReasLib.Analysis.Convex.SubdifferentialExistence
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_50a98caf12e4e90a54b45bc0




                                                                               

universe u

section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

                                                                                     
                                                                                                 
                                                                                       
                                                          
                                                                                               
                                            

abbrev recovered_0 (f : E → ℝ) (x : E) : Set (StrongDual ℝ E) :=
  strongDualSubdifferential (fun y ↦ (f y : EReal)) x


example : @recovered_0 = (by first | exact @_root_.subdifferentialAt | (apply _root_.subdifferentialAt <;> assumption) | (intros; apply _root_.subdifferentialAt <;> assumption)) := rfl
#print axioms recovered_0
end

section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

                                                                                
                                                                                              
                                                                                          
                                                                                          
                                                                                   
                           
                                                                                                
                 

theorem recovered_1 {f : E → ℝ} (hf : ConvexOn ℝ Set.univ f) (x : E) :
    (subdifferentialAt f x).Nonempty := by
  first
  | exact _root_.subdifferentialAt_nonempty_of_convexOn
  | exact _root_.subdifferentialAt_nonempty_of_convexOn (f := f) (hf := hf) (x := x)
  | solve | apply _root_.subdifferentialAt_nonempty_of_convexOn <;> assumption
  | solve | symm; apply _root_.subdifferentialAt_nonempty_of_convexOn <;> assumption

#print axioms recovered_1
end

section

open InnerProductSpace (toDualMap)

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

                                                                                        
                                                                                               
                                                                                              
                                                                                        

abbrev recovered_2 (f : E → ℝ) (x : E) : Set E :=
  euclideanSubdifferential (fun y ↦ (f y : EReal)) x

                                                                                      
                                                                         

example : @recovered_2 = (by first | exact @_root_.euclideanSubdifferentialAt | (apply _root_.euclideanSubdifferentialAt <;> assumption) | (intros; apply _root_.euclideanSubdifferentialAt <;> assumption)) := rfl
#print axioms recovered_2

@[simp] theorem recovered_3
    {f : E → ℝ} {x z : E} :
    z ∈ euclideanSubdifferentialAt f x ↔
      toDualMap ℝ E z ∈ subdifferentialAt f x := by
  first
  | exact _root_.mem_euclideanSubdifferentialAt_iff
  | exact _root_.mem_euclideanSubdifferentialAt_iff (f := f) (x := x) (z := z)
  | solve | apply _root_.mem_euclideanSubdifferentialAt_iff <;> assumption
  | solve | symm; apply _root_.mem_euclideanSubdifferentialAt_iff <;> assumption

#print axioms recovered_3
end



end Recovery_F_50a98caf12e4e90a54b45bc0
