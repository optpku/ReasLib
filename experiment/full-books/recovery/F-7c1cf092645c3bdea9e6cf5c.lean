import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap07.Definition_7_10
import ReasLib.Analysis.Matrix.Spectrum
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_7c1cf092645c3bdea9e6cf5c



                                                                               

open Matrix

noncomputable section

section

variable {n : ℕ}

local notation "𝕊" => selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ)

                                                                                                 
                                                                                                   
                                                                                            
                                                                                            

                                                                                                 
                                                 

noncomputable def recovered_0 (X : 𝕊) : Fin n → ℝ :=
  fun i ↦ (X.property.isHermitian).eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm i)

                                                                                                
                                                                                             
                                       
                                                                                                  
       

example : @recovered_0 = (by first | exact @_root_.symmetric_eigenvalue_function | (apply _root_.symmetric_eigenvalue_function <;> assumption) | (intros; apply _root_.symmetric_eigenvalue_function <;> assumption)) := rfl
#print axioms recovered_0

@[simp] theorem recovered_1 (X : 𝕊) (i : Fin n) :
    symmetric_eigenvalue_function X i =
      (X.property.isHermitian).eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm i) := by
  first
  | exact _root_.symmetric_eigenvalue_function_apply
  | exact _root_.symmetric_eigenvalue_function_apply (X := X) (i := i)
  | solve | apply _root_.symmetric_eigenvalue_function_apply <;> assumption
  | solve | symm; apply _root_.symmetric_eigenvalue_function_apply <;> assumption

#print axioms recovered_1

theorem recovered_2 (X : 𝕊) :
    Antitone (symmetric_eigenvalue_function X) := by
  first
  | exact _root_.symmetric_eigenvalue_function_antitone
  | exact _root_.symmetric_eigenvalue_function_antitone (X := X)
  | solve | apply _root_.symmetric_eigenvalue_function_antitone <;> assumption
  | solve | symm; apply _root_.symmetric_eigenvalue_function_antitone <;> assumption

#print axioms recovered_2
end


end


end Recovery_F_7c1cf092645c3bdea9e6cf5c
