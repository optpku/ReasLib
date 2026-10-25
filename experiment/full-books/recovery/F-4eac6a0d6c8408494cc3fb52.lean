import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Example_2_10
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Proposition_2_13
import ReasLib.Analysis.Convex.SupportFunction
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_4eac6a0d6c8408494cc3fb52



                                                                               

open Matrix

noncomputable section

section

variable {n : ℕ} [Nonempty (Fin n)] (y : Fin n → ℝ)

                                                                                                 
                              

theorem recovered_0 :
    support_function (stdSimplex ℝ (Fin n)) (dotProductEquiv ℝ (Fin n) y) =
      Finset.univ.sup' Finset.univ_nonempty (fun i ↦ (y i : EReal)) := by
  simpa [Finset.sup'_univ_eq_ciSup] using support_function_unit_simplex_eq_coordinate_max y
#print axioms recovered_0
alias «support_function_unit_simplex_eq_coordinate_sup'» := recovered_0
end


end


end Recovery_F_4eac6a0d6c8408494cc3fb52
