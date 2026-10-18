import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Proposition_3_35
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_e6ccfb940e4c1136af9db27b








-- Declarations for this item will be appended below by the statement pipeline.

open scoped BigOperators

noncomputable section

/- Proposition 3.35 is `source-facing`: its primitive data are the entropy-linear objective and
the resulting softmax point. The `core/canonical` owner declarations remain the simplex
`stdSimplex ℝ (Fin n)`, the multiplier condition `IsStdSimplexMultiplier`, and the
optimality criterion `isMinOn_stdSimplex_iff_exists_subgradient_vector_and_multiplier` from
Corollary 3.33. This file therefore keeps only the concrete source objective and its canonical
optimizer, without introducing a parallel wrapper for simplex optimality. -/
-- Semantic recall: leansearch confirmed `stdSimplex` as the canonical mathlib owner for the
-- simplex constraint used here.

section

variable {n : ℕ}

/-  The softmax point attached to `y`, with coordinates `exp (y i)` normalized to sum to `1`. -/

def recovered_0 (y : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ Real.exp (y i) / ∑ j, Real.exp (y j)

/-  The entropy-linear objective
`x ↦ ∑ i, x i * log (x i) - ∑ i, y i * x i` on `ℝ^n`, modeled as `Fin n → ℝ`. -/

example : @recovered_0 = @_root_.softmax_point := rfl
#print axioms recovered_0

def recovered_1 (y x : Fin n → ℝ) : ℝ :=
  ∑ i, x i * Real.log (x i) - ∑ i, y i * x i

/-  Every coordinate of the softmax point is strictly positive. -/

example : @recovered_1 = @_root_.entropy_linear_objective := rfl
#print axioms recovered_1

theorem recovered_2 (y : Fin n → ℝ) (i : Fin n) :
    0 < softmax_point y i := by
  first
  | exact _root_.softmax_point_pos
  | exact _root_.softmax_point_pos (y := y) (i := i)
  | solve | apply _root_.softmax_point_pos <;> assumption

#print axioms recovered_2

@[simp] theorem recovered_3 [NeZero n] (y : Fin n → ℝ) :
    ∑ i, softmax_point y i = 1 := by
  first
  | exact _root_.sum_softmax_point
  | exact _root_.sum_softmax_point (y := y)
  | solve | apply _root_.sum_softmax_point <;> assumption

#print axioms recovered_3

theorem recovered_4 [NeZero n] (y : Fin n → ℝ) :
    softmax_point y ∈ stdSimplex ℝ (Fin n) := by
  first
  | exact _root_.softmax_point_mem_stdSimplex
  | exact _root_.softmax_point_mem_stdSimplex (y := y)
  | solve | apply _root_.softmax_point_mem_stdSimplex <;> assumption

#print axioms recovered_4

theorem recovered_5 (y : Fin n → ℝ) (c : ℝ) :
    softmax_point (fun i ↦ y i + c) = softmax_point y := by
  first
  | exact _root_.softmax_point_add_const
  | exact _root_.softmax_point_add_const (y := y) (c := c)
  | solve | apply _root_.softmax_point_add_const <;> assumption

#print axioms recovered_5

lemma recovered_6 {x : Fin n → ℝ} (hx : x ∈ stdSimplex ℝ (Fin n)) : NeZero n := by
  first
  | exact _root_.neZero_of_mem_stdSimplex
  | exact _root_.neZero_of_mem_stdSimplex (x := x) (hx := hx)
  | solve | apply _root_.neZero_of_mem_stdSimplex <;> assumption

#print axioms recovered_6

lemma recovered_7 (y : Fin n → ℝ) (i : Fin n) :
    Real.log (softmax_point y i) = y i - Real.log (∑ j, Real.exp (y j)) := by
  first
  | exact _root_.softmax_point_log
  | exact _root_.softmax_point_log (y := y) (i := i)
  | solve | apply _root_.softmax_point_log <;> assumption

#print axioms recovered_7

lemma recovered_8 [NeZero n] (y : Fin n → ℝ) :
    entropy_linear_objective y (softmax_point y) = -Real.log (∑ j, Real.exp (y j)) := by
  first
  | exact _root_.entropyLinearObjective_softmax_eq_negLogSumExp
  | exact _root_.entropyLinearObjective_softmax_eq_negLogSumExp (y := y)
  | solve | apply _root_.entropyLinearObjective_softmax_eq_negLogSumExp <;> assumption

#print axioms recovered_8

lemma recovered_9
    (y x : Fin n → ℝ) (hx : x ∈ stdSimplex ℝ (Fin n)) :
    entropy_linear_objective y (softmax_point y) - entropy_linear_objective y x =
      ∑ i, x i * Real.log (softmax_point y i / x i) := by
  first
  | exact _root_.entropyLinearObjective_softmaxGap_eq_sumLogRatio
  | exact _root_.entropyLinearObjective_softmaxGap_eq_sumLogRatio (y := y) (x := x) (hx := hx)
  | solve | apply _root_.entropyLinearObjective_softmaxGap_eq_sumLogRatio <;> assumption

#print axioms recovered_9

lemma recovered_10
    (y x : Fin n → ℝ) (hx : x ∈ stdSimplex ℝ (Fin n)) :
    Real.log (∏ i, (softmax_point y i / x i) ^ x i) =
      ∑ i, x i * Real.log (softmax_point y i / x i) := by
  first
  | exact _root_.softmaxRatio_logProd_eq_sumLogRatio
  | exact _root_.softmaxRatio_logProd_eq_sumLogRatio (y := y) (x := x) (hx := hx)
  | solve | apply _root_.softmaxRatio_logProd_eq_sumLogRatio <;> assumption

#print axioms recovered_10

lemma recovered_11
    (y x : Fin n → ℝ) (hx : x ∈ stdSimplex ℝ (Fin n)) :
    ∑ i, x i * (softmax_point y i / x i) ≤ 1 := by
  first
  | exact _root_.softmaxRatio_arithMean_le_one
  | exact _root_.softmaxRatio_arithMean_le_one (y := y) (x := x) (hx := hx)
  | solve | apply _root_.softmaxRatio_arithMean_le_one <;> assumption

#print axioms recovered_11

lemma recovered_12
    (y x : Fin n → ℝ) (hx : x ∈ stdSimplex ℝ (Fin n)) :
    entropy_linear_objective y (softmax_point y) ≤ entropy_linear_objective y x := by
  first
  | exact _root_.entropyLinearObjective_softmax_le
  | exact _root_.entropyLinearObjective_softmax_le (y := y) (x := x) (hx := hx)
  | solve | apply _root_.entropyLinearObjective_softmax_le <;> assumption

#print axioms recovered_12

lemma recovered_13
    (y x : Fin n → ℝ) (hx : x ∈ stdSimplex ℝ (Fin n))
    (heq : entropy_linear_objective y x = entropy_linear_objective y (softmax_point y)) :
    x = softmax_point y := by
  first
  | exact _root_.softmax_eq_of_objective_eq
  | exact _root_.softmax_eq_of_objective_eq (y := y) (x := x) (hx := hx) (heq := heq)
  | solve | apply _root_.softmax_eq_of_objective_eq <;> assumption

#print axioms recovered_13

theorem recovered_14
    (y xstar : Fin n → ℝ)
    (hxstar_mem : xstar ∈ stdSimplex ℝ (Fin n))
    (hmin : IsMinOn (entropy_linear_objective y) (stdSimplex ℝ (Fin n)) xstar) :
    ∀ i, 0 < xstar i := by
  first
  | exact _root_.isMinOn_stdSimplex_entropyLinearObjective_pos
  | exact _root_.isMinOn_stdSimplex_entropyLinearObjective_pos (y := y) (xstar := xstar) (hxstar_mem := hxstar_mem) (hmin := hmin)
  | solve | apply _root_.isMinOn_stdSimplex_entropyLinearObjective_pos <;> assumption

#print axioms recovered_14

theorem recovered_15
    (y xstar : Fin n → ℝ)
    (hxstar_mem : xstar ∈ stdSimplex ℝ (Fin n))
    (hxstar_pos : ∀ i, 0 < xstar i)
    (hmin : IsMinOn (entropy_linear_objective y) (stdSimplex ℝ (Fin n)) xstar) :
    xstar = softmax_point y := by
  first
  | exact _root_.softmax_eq_of_min_pos
  | exact _root_.softmax_eq_of_min_pos (y := y) (xstar := xstar) (hxstar_mem := hxstar_mem) (hxstar_pos := hxstar_pos) (hmin := hmin)
  | solve | apply _root_.softmax_eq_of_min_pos <;> assumption

#print axioms recovered_15

theorem recovered_16
    (y xstar : Fin n → ℝ)
    (hxstar_mem : xstar ∈ stdSimplex ℝ (Fin n))
    (hmin : IsMinOn (entropy_linear_objective y) (stdSimplex ℝ (Fin n)) xstar) :
    xstar = softmax_point y := by
  first
  | exact _root_.softmax_eq_of_min
  | exact _root_.softmax_eq_of_min (y := y) (xstar := xstar) (hxstar_mem := hxstar_mem) (hmin := hmin)
  | solve | apply _root_.softmax_eq_of_min <;> assumption

#print axioms recovered_16
end


end


end Recovery_F_e6ccfb940e4c1136af9db27b
