import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap01.Definition_1_27
import ReasLib.Analysis.Order.SignVector
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_1775d941d06ae16ecbbf5f57



                                                                               

section

variable {n : ℕ}

                                                                                      
                                                                                               

noncomputable def recovered_0 (x : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ if 0 ≤ x i then 1 else -1

                                                                                                  

example : @recovered_0 = @_root_.sgn := rfl
#print axioms recovered_0

@[simp] theorem recovered_1 (x : Fin n → ℝ) (i : Fin n) :
    sgn x i = if 0 ≤ x i then 1 else -1 := by
  first
  | exact _root_.sgn_apply
  | exact _root_.sgn_apply (x := x) (i := i)
  | solve | apply _root_.sgn_apply <;> assumption

#print axioms recovered_1
end



end Recovery_F_1775d941d06ae16ecbbf5f57
