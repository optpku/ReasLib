import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap08.Theorem_8_17_1
import ReasLib.Analysis.MetricSpace.DistanceToSets
import ReasLib.Analysis.Real.Sqrt
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_09390b09dda54b612483cbb7



                                                                               

universe u

section

variable {E : Type u} [PseudoMetricSpace E]

                                                                                               
               

lemma recovered_0
    (x0 : E) (XStar : Set E) (Lf : ℝ) (hLf : 0 ≤ Lf) :
    0 ≤ Lf * Metric.infDist x0 XStar := by
                                                                
  exact mul_nonneg hLf (Metric.infDist_nonneg)
#print axioms recovered_0
alias «rate_bound_numerator_nonneg» := recovered_0

lemma recovered_1
    (M ε : ℝ) (k : ℕ) (hM : 0 ≤ M) (hε : 0 < ε)
    (h_bound : M / Real.sqrt ((k : ℝ) + 1) ≤ ε) :
    M ^ (2 : ℕ) / ε ^ (2 : ℕ) - 1 ≤ (k : ℝ) := by
  first
  | exact _root_.iteration_count_lb_of_rate_bound
  | exact _root_.iteration_count_lb_of_rate_bound (M := M) (ε := ε) (k := k) (hM := hM) (hε := hε) (h_bound := h_bound)
  | solve | apply _root_.iteration_count_lb_of_rate_bound <;> assumption
  | solve | symm; apply _root_.iteration_count_lb_of_rate_bound <;> assumption

#print axioms recovered_1
alias «iteration_count_lb_of_rate_bound» := recovered_1

lemma recovered_2
    (M ε : ℝ) (k : ℕ) (hM : 0 ≤ M) (hε : 0 < ε)
    (hk : M ^ (2 : ℕ) / ε ^ (2 : ℕ) - 1 ≤ (k : ℝ)) :
    M / Real.sqrt ((k : ℝ) + 1) ≤ ε := by
  first
  | exact _root_.rate_bound_of_iteration_count_lb
  | exact _root_.rate_bound_of_iteration_count_lb (M := M) (ε := ε) (k := k) (hM := hM) (hε := hε) (hk := hk)
  | solve | apply _root_.rate_bound_of_iteration_count_lb <;> assumption
  | solve | symm; apply _root_.rate_bound_of_iteration_count_lb <;> assumption

#print axioms recovered_2
alias «rate_bound_of_iteration_count_lb» := recovered_2

theorem recovered_3
    (x0 : E) (XStar : Set E) (Lf ε : ℝ) (k : ℕ)
    (hLf : 0 ≤ Lf) (hε : 0 < ε) :
    Lf * Metric.infDist x0 XStar / Real.sqrt (k + 1) ≤ ε ↔
      Lf ^ (2 : ℕ) * Metric.infDist x0 XStar ^ (2 : ℕ) / ε ^ (2 : ℕ) - 1 ≤ (k : ℝ) := by
  first
  | exact _root_.rate_bound_le_epsilon_iff_iteration_count_lb
  | exact _root_.rate_bound_le_epsilon_iff_iteration_count_lb (x0 := x0) (XStar := XStar) (Lf := Lf) (ε := ε) (k := k) (hLf := hLf) (hε := hε)
  | solve | apply _root_.rate_bound_le_epsilon_iff_iteration_count_lb <;> assumption
  | solve | symm; apply _root_.rate_bound_le_epsilon_iff_iteration_count_lb <;> assumption

#print axioms recovered_3
alias «rate_bound_le_epsilon_iff_iteration_count_lb» := recovered_3

theorem recovered_4
    (x0 : E) (XStar : Set E) (fBest fOpt Lf ε : ℝ) (k : ℕ)
    (h_rate : fBest - fOpt ≤ Lf * Metric.infDist x0 XStar / Real.sqrt (k + 1))
    (h_bound : Lf * Metric.infDist x0 XStar / Real.sqrt (k + 1) ≤ ε) :
    fBest - fOpt ≤ ε := by
                                                                                          
  exact h_rate.trans h_bound
#print axioms recovered_4
alias «best_function_value_gap_le_epsilon_of_rate_bound» := recovered_4
end



end Recovery_F_09390b09dda54b612483cbb7
