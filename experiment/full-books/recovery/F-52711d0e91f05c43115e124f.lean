import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap07.Definition_7_13
import FirstOrderMethodsOptimization_Beck_2017.Chap01.Definition_1_30
import ReasLib.Analysis.Matrix.Spectrum
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_52711d0e91f05c43115e124f




                                                                               

open scoped BigOperators Matrix
open Matrix

noncomputable section

section

variable {n : ℕ}

local notation "𝕊" => symmetricMatrices n

                                                                                                
                                                            

noncomputable def recovered_0 (X : 𝕊) : ℝ :=
  let hX := X.property.isHermitian
  ∑ i, |hX.eigenvalues i|

                                                                                             
                                                                                              
               
                                                                                                   
                                               

example : @recovered_0 = (by first | exact @_root_.symmetric_schatten_one_norm | (apply _root_.symmetric_schatten_one_norm <;> assumption) | (intros; apply _root_.symmetric_schatten_one_norm <;> assumption)) := rfl
#print axioms recovered_0

@[simp] theorem recovered_1 (X : 𝕊) :
    symmetric_schatten_one_norm X = (let hX := X.property.isHermitian; ∑ i, |hX.eigenvalues i|) := by
  first
  | exact _root_.symmetric_schatten_one_norm_apply
  | exact _root_.symmetric_schatten_one_norm_apply (X := X)
  | solve | apply _root_.symmetric_schatten_one_norm_apply <;> assumption
  | solve | symm; apply _root_.symmetric_schatten_one_norm_apply <;> assumption

#print axioms recovered_1

                                                                                            
                                                                               
                                                                                                
                                                         

@[simp] theorem recovered_2 (X : 𝕊) :
    symmetric_schatten_one_norm X = ∑ i, |X.property.isHermitian.eigenvalues i| := by
  first
  | exact _root_.symmetric_schatten_one_norm_apply
  | exact _root_.symmetric_schatten_one_norm_apply (X := X)
  | solve | apply _root_.symmetric_schatten_one_norm_apply <;> assumption
  | solve | symm; apply _root_.symmetric_schatten_one_norm_apply <;> assumption

#print axioms recovered_2

@[simp] theorem recovered_3 (X : 𝕊) :
    ‖X‖ₛ₁ = (let hX := X.property.isHermitian; ∑ i, |hX.eigenvalues i|) := by
  first
  | exact _root_.symmetric_schatten_one_norm_apply
  | exact _root_.symmetric_schatten_one_norm_apply (X := X)
  | solve | apply _root_.symmetric_schatten_one_norm_apply <;> assumption
  | solve | symm; apply _root_.symmetric_schatten_one_norm_apply <;> assumption

#print axioms recovered_3

theorem recovered_4 (X : 𝕊) :
    0 ≤ ‖X‖ₛ₁ := by
  first
  | exact _root_.symmetric_schatten_one_norm_nonneg
  | exact _root_.symmetric_schatten_one_norm_nonneg (X := X)
  | solve | apply _root_.symmetric_schatten_one_norm_nonneg <;> assumption
  | solve | symm; apply _root_.symmetric_schatten_one_norm_nonneg <;> assumption

#print axioms recovered_4
end


end


end Recovery_F_52711d0e91f05c43115e124f
