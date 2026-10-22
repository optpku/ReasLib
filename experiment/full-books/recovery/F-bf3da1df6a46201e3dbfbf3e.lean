import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap13.Text_13_3
import ReasLib.Analysis.Matrix.ConvexHull
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_bf3da1df6a46201e3dbfbf3e



                                                                               

open Matrix

section

variable {n l : ℕ}

                                                                                            
                                                                                                
                                                                                                
                                                                                         
                                                                                              

  
                                                                                               
                                                                                                 
                                                                                       
                                         
  
                                                                                              
                           

theorem recovered_0
    (A : Matrix (Fin n) (Fin l) ℝ) :
    convexHull ℝ (Set.range A.col) = A.mulVecLin '' stdSimplex ℝ (Fin l) := by
  first
  | exact _root_.convexHull_columns_eq_image_stdSimplex
  | exact _root_.convexHull_columns_eq_image_stdSimplex (A := A)
  | solve | apply _root_.convexHull_columns_eq_image_stdSimplex <;> assumption
  | solve | symm; apply _root_.convexHull_columns_eq_image_stdSimplex <;> assumption

#print axioms recovered_0

theorem recovered_1
    {A : Matrix (Fin n) (Fin l) ℝ} {x : Fin n → ℝ} :
    x ∈ convexHull ℝ (Set.range A.col) ↔
      ∃ v : stdSimplex ℝ (Fin l), x = A *ᵥ (v : Fin l → ℝ) := by
  first
  | exact _root_.mem_convexHull_columns_iff_exists_stdSimplex
  | exact _root_.mem_convexHull_columns_iff_exists_stdSimplex (A := A) (x := x)
  | solve | apply _root_.mem_convexHull_columns_iff_exists_stdSimplex <;> assumption
  | solve | symm; apply _root_.mem_convexHull_columns_iff_exists_stdSimplex <;> assumption

#print axioms recovered_1
end



end Recovery_F_bf3da1df6a46201e3dbfbf3e
