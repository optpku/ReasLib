import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap01.Definition_1_10
import ReasLib.Analysis.InnerProductSpace.Hyperplane
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_9ddcaa516dc1c44ec1ab9cc6



                                                                               

universe u

open WithLp
open scoped RealInnerProductSpace

section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

                                                                                               
                                                                                             
                                                     

noncomputable def recovered_0 (a : E) (b : ℝ) : AffineSubspace ℝ E :=
  (affineSpan ℝ ({b} : Set ℝ)).comap (((innerSL ℝ a).toLinearMap).toAffineMap)

                                                                                             
                          
                                                                                           

example : @recovered_0 = @_root_.hyperplane := rfl
#print axioms recovered_0

@[simp] theorem recovered_1 (a : E) (b : ℝ) (x : E) :
    x ∈ hyperplane a b ↔ ⟪a, x⟫ = b := by
  first
  | exact _root_.mem_hyperplane_iff
  | exact _root_.mem_hyperplane_iff (a := a) (b := b) (x := x)
  | solve | apply _root_.mem_hyperplane_iff <;> assumption

#print axioms recovered_1
section

variable {ι : Type*} [Fintype ι]

                                                                                          
                                       

noncomputable def recovered_2 (a : ι → ℝ) (b : ℝ) : Set (ι → ℝ) :=
  (toLp 2) ⁻¹' (hyperplane (toLp 2 a) b : Set (EuclideanSpace ℝ ι))

                                                                                        
                                                                                           
                                                                                  
                                                                           
                        

example : @recovered_2 = @_root_.coordinateHyperplane := rfl
#print axioms recovered_2

@[simp] theorem recovered_3 (a x : ι → ℝ) (b : ℝ) :
    x ∈ coordinateHyperplane a b ↔ dotProduct a x = b := by
  first
  | exact _root_.mem_coordinateHyperplane_iff
  | exact _root_.mem_coordinateHyperplane_iff (a := a) (x := x) (b := b)
  | solve | apply _root_.mem_coordinateHyperplane_iff <;> assumption

#print axioms recovered_3
end

end



end Recovery_F_9ddcaa516dc1c44ec1ab9cc6
