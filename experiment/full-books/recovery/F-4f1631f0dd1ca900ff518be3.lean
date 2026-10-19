import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap13.Example_13_11
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_4f1631f0dd1ca900ff518be3

open Lean Elab Term in
elab "recoveryPrivate% " key:str : term => do
  let env ← getEnv
  let requested := key.getString
  let some (name, _) := env.constants.toList.find? (fun (name, _) => name.toString == requested)
    | throwError "Private proof was not found"
  Lean.Meta.mkConstWithFreshMVarLevels name











noncomputable section

open InnerProductSpace (toDualMap)
open Matrix
open Metric
open scoped Gradient RealInnerProductSpace

                                                                                           
local notation "Λ[" a "]" => primalCounterparts a

section

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "B" => closedBall (0 : E) 1
variable (A : Matrix (Fin n) (Fin n) ℝ)
local notation "qA" => quadratic_affine_function_on_lp (2 : ENNReal) (-A) 0 0


private theorem recovered_0 (x : E) :
    qA x = -((1 / 2 : ℝ) * ⟪A.toEuclideanLin x, x⟫) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap13.Example_13_11.0.qA_apply")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap13.Example_13_11.0.qA_apply") (x := x)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap13.Example_13_11.0.qA_apply") <;> assumption

#print axioms recovered_0

private theorem recovered_1
    {x : E} (hx : x ∈ effective_domain (extendedIndicator B)) :
    composite_model_objective (Function.toEReal qA) (extendedIndicator B) x =
      ((qA x : ℝ) : EReal) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap13.Example_13_11.0.qA_composite_model_objective_eq_coe_real_of_mem_effective_domain")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap13.Example_13_11.0.qA_composite_model_objective_eq_coe_real_of_mem_effective_domain") (x := x) (hx := hx)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap13.Example_13_11.0.qA_composite_model_objective_eq_coe_real_of_mem_effective_domain") <;> assumption

#print axioms recovered_1

private theorem recovered_2
    {x p : E} (hx : x ∈ effective_domain (extendedIndicator B))
    (hp : p ∈ effective_domain (extendedIndicator B))
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    x + α • (p - x) ∈ effective_domain (extendedIndicator B) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap13.Example_13_11.0.qA_trial_mem_effective_domain_of_mem_Icc")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap13.Example_13_11.0.qA_trial_mem_effective_domain_of_mem_Icc") (x := x) (p := p) (hx := hx) (hp := hp) (α := α) (hα := hα)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap13.Example_13_11.0.qA_trial_mem_effective_domain_of_mem_Icc") <;> assumption

#print axioms recovered_2

lemma recovered_3
    (hA : A.PosSemidef) (x : E) :
    HasGradientAt qA (-A.toEuclideanLin x) x := by
  first
  | exact _root_.qA_hasGradientAt
  | exact _root_.qA_hasGradientAt (hA := hA) (x := x)
  | solve | apply _root_.qA_hasGradientAt <;> assumption

#print axioms recovered_3

lemma recovered_4
    (hA : A.PosSemidef) {x : E} (hx : x ∈ B)
    (hns : ¬ is_stationary_point_on qA B x) :
    A.toEuclideanLin x ≠ 0 := by
  first
  | exact _root_.matrix_image_ne_zero_of_not_stationary_on_ball
  | exact _root_.matrix_image_ne_zero_of_not_stationary_on_ball (hA := hA) (x := x) (hx := hx) (hns := hns)
  | solve | apply _root_.matrix_image_ne_zero_of_not_stationary_on_ball <;> assumption

#print axioms recovered_4

lemma recovered_5
    (hA : A.PosSemidef) {x p : E} (hx : x ∈ B)
    (hp : p ∈ generalized_conditional_gradient_argmin qA (extendedIndicator B) x)
    (hns : ¬ is_stationary_point_on qA B x) :
    p = ‖A.toEuclideanLin x‖⁻¹ • A.toEuclideanLin x := by
  first
  | exact _root_.argmin_eq_normalized_matrix_image
  | exact _root_.argmin_eq_normalized_matrix_image (hA := hA) (x := x) (p := p) (hx := hx) (hp := hp) (hns := hns)
  | solve | apply _root_.argmin_eq_normalized_matrix_image <;> assumption

#print axioms recovered_5

lemma recovered_6
    (hA : A.PosSemidef) (x p : E) (s : ℝ) :
    qA (x + s • (p - x)) =
      qA x + s * ⟪∇ qA x, p - x⟫ -
        (1 / 2 : ℝ) * s ^ (2 : ℕ) * ⟪A.toEuclideanLin (p - x), p - x⟫ := by
  first
  | exact _root_.quadratic_segment_eq_initial_add_linear_curvature
  | exact _root_.quadratic_segment_eq_initial_add_linear_curvature (hA := hA) (x := x) (p := p) (s := s)
  | solve | apply _root_.quadratic_segment_eq_initial_add_linear_curvature <;> assumption

#print axioms recovered_6

lemma recovered_7
    (hA : A.PosSemidef) (x p : E) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ (1 / 2 : ℝ) * s * (1 - s) * ⟪A.toEuclideanLin (p - x), p - x⟫ := by
  first
  | exact _root_.secant_gap_nonneg_of_posSemidef
  | exact _root_.secant_gap_nonneg_of_posSemidef (hA := hA) (x := x) (p := p) (s := s) (hs := hs)
  | solve | apply _root_.secant_gap_nonneg_of_posSemidef <;> assumption

#print axioms recovered_7

lemma recovered_8
    (hA : A.PosSemidef) (x p : E) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    (1 - s) * qA x + s * qA p ≤ qA (x + s • (p - x)) := by
  first
  | exact _root_.quadratic_segment_ge_endpoint_combo
  | exact _root_.quadratic_segment_ge_endpoint_combo (hA := hA) (x := x) (p := p) (s := s) (hs := hs)
  | solve | apply _root_.quadratic_segment_ge_endpoint_combo <;> assumption

#print axioms recovered_8

lemma recovered_9
    (hA : A.PosSemidef) {x p : E}
    (hinner_lt : ⟪∇ qA x, p - x⟫ < 0) :
    qA p < qA x := by
  first
  | exact _root_.quadratic_endpoint_lt_initial_of_inner_lt_zero
  | exact _root_.quadratic_endpoint_lt_initial_of_inner_lt_zero (hA := hA) (x := x) (p := p) (hinner_lt := hinner_lt)
  | solve | apply _root_.quadratic_endpoint_lt_initial_of_inner_lt_zero <;> assumption

#print axioms recovered_9

lemma recovered_10
    {φ : ℝ → ℝ} {τ : ℝ}
    (hτ : τ ∈ Set.Icc (0 : ℝ) 1)
    (hmin_right : φ τ ≤ φ 1)
    (hsecant : (1 - τ) * φ 0 + τ * φ 1 ≤ φ τ)
    (hend : φ 1 < φ 0) :
    τ = 1 := by
  first
  | exact _root_.eq_right_endpoint_of_min_le_right_of_secant
  | exact _root_.eq_right_endpoint_of_min_le_right_of_secant (φ := φ) (τ := τ) (hτ := hτ) (hmin_right := hmin_right) (hsecant := hsecant) (hend := hend)
  | solve | apply _root_.eq_right_endpoint_of_min_le_right_of_secant <;> assumption

#print axioms recovered_10

lemma recovered_11
    {x p : E} {τ : ℝ}
    (hx : x ∈ B) (hp : p ∈ B)
    (ht : τ ∈ conditional_gradient_exact_line_search_stepsizes
      (composite_model_objective (Function.toEReal qA) (extendedIndicator B)) x p) :
    qA (x + τ • (p - x)) ≤ qA p := by
  first
  | exact _root_.exact_line_search_real_compare_endpoint_on_feasible_segment
  | exact _root_.exact_line_search_real_compare_endpoint_on_feasible_segment (x := x) (p := p) (τ := τ) (hx := hx) (hp := hp) (ht := ht)
  | solve | apply _root_.exact_line_search_real_compare_endpoint_on_feasible_segment <;> assumption

#print axioms recovered_11

lemma recovered_12
    (hA : A.PosSemidef) {x p : E} {τ : ℝ}
    (hx : x ∈ B) (hp : p ∈ B)
    (ht : τ ∈ conditional_gradient_exact_line_search_stepsizes
      (composite_model_objective (Function.toEReal qA) (extendedIndicator B)) x p)
    (hend : qA p < qA x) :
    τ = 1 := by
  first
  | exact _root_.exact_line_search_stepsize_eq_one_of_endpoint_improvement
  | exact _root_.exact_line_search_stepsize_eq_one_of_endpoint_improvement (hA := hA) (x := x) (p := p) (τ := τ) (hx := hx) (hp := hp) (ht := ht) (hend := hend)
  | solve | apply _root_.exact_line_search_stepsize_eq_one_of_endpoint_improvement <;> assumption

#print axioms recovered_12

theorem recovered_13
    (hA : A.PosSemidef)
    {x p : ℕ → E} {t : ℕ → Set.Icc (0 : ℝ) 1}
    (htraj :
      is_generalized_conditional_gradient_trajectory
        qA (extendedIndicator B) x p t)
    (hline :
      uses_generalized_conditional_gradient_exact_line_search_rule
        qA (extendedIndicator B) x p t)
    (k : ℕ)
    (hk : ¬ is_stationary_point_on qA B (x k)) :
    x (k + 1) = ‖A.toEuclideanLin (x k)‖⁻¹ • A.toEuclideanLin (x k) := by
  first
  | exact _root_.generalized_conditional_gradient_step_eq_power_method_of_not_stationary
  | exact _root_.generalized_conditional_gradient_step_eq_power_method_of_not_stationary (hA := hA) (x := x) (p := p) (t := t) (htraj := htraj) (hline := hline) (k := k) (hk := hk)
  | solve | apply _root_.generalized_conditional_gradient_step_eq_power_method_of_not_stationary <;> assumption

#print axioms recovered_13
end


end


end Recovery_F_4f1631f0dd1ca900ff518be3
