import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Theorem_3_21
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Lemma_2_4
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Proposition_3_10
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Theorem_3_3
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Theorem_3_4
import Mathlib.Analysis.LocallyConvex.Separation
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_d9ba9d4476ca59b087948b22







                                                                               

open scoped Pointwise
open Filter
open scoped Topology

universe u

section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {f : E → ℝ} {g : ℝ → ℝ} {x : E}

  
                                                                                                
                                                                                                 
                                                                                                 
                                     
  
recall subdifferentialAt

                                                                                             
                       

lemma recovered_0
    {f : E → ℝ} (hf : ConvexOn ℝ Set.univ f) :
    is_convex_function (fun y ↦ (f y : EReal)) := by
  first
  | exact _root_.is_convexFunction_coe_of_convexOn
  | exact _root_.is_convexFunction_coe_of_convexOn (f := f) (hf := hf)
  | solve | apply _root_.is_convexFunction_coe_of_convexOn <;> assumption
  | solve | symm; apply _root_.is_convexFunction_coe_of_convexOn <;> assumption

#print axioms recovered_0

lemma recovered_1
    (φ : Module.Dual ℝ E) (d : E) :
    ContinuousLinearMap.apply ℝ ℝ d (LinearMap.toContinuousLinearMap φ) = φ d := by
  first
  | exact _root_.toContinuousLinearMap_apply_eq_eval
  | exact _root_.toContinuousLinearMap_apply_eq_eval (φ := φ) (d := d)
  | solve | apply _root_.toContinuousLinearMap_apply_eq_eval <;> assumption
  | solve | symm; apply _root_.toContinuousLinearMap_apply_eq_eval <;> assumption

#print axioms recovered_1

lemma recovered_2
    (hf : ConvexOn ℝ Set.univ f) (hg_diff : DifferentiableAt ℝ g (f x))
    (d : E) :
    directional_derivative (fun y ↦ ((g (f y)) : EReal)) x d =
      ((deriv g (f x) : ℝ) : EReal) * directional_derivative (fun y ↦ (f y : EReal)) x d := by
  first
  | exact _root_.directional_derivative_comp_eq_smul
  | exact _root_.directional_derivative_comp_eq_smul (hf := hf) (hg_diff := hg_diff) (d := d)
  | solve | apply _root_.directional_derivative_comp_eq_smul <;> assumption
  | solve | symm; apply _root_.directional_derivative_comp_eq_smul <;> assumption

#print axioms recovered_2

lemma recovered_3
    (hf : ConvexOn ℝ Set.univ f) (x : E) (d : E) :
    support_function (subdifferentialAt f x) (ContinuousLinearMap.apply ℝ ℝ d) =
      directional_derivative (fun y ↦ (f y : EReal)) x d := by
  first
  | exact _root_.support_function_subdifferentialAt_eq_directional_derivative
  | exact _root_.support_function_subdifferentialAt_eq_directional_derivative (hf := hf) (x := x) (d := d)
  | solve | apply _root_.support_function_subdifferentialAt_eq_directional_derivative <;> assumption
  | solve | symm; apply _root_.support_function_subdifferentialAt_eq_directional_derivative <;> assumption

#print axioms recovered_3

lemma recovered_4
    (Λ : StrongDual ℝ (StrongDual ℝ E)) :
    ∃ d : E, Λ = ContinuousLinearMap.apply ℝ ℝ d := by
  first
  | exact _root_.continuousLinearFunctionalOnStrongDual_eq_evalAtPoint
  | exact _root_.continuousLinearFunctionalOnStrongDual_eq_evalAtPoint (Λ := Λ)
  | solve | apply _root_.continuousLinearFunctionalOnStrongDual_eq_evalAtPoint <;> assumption
  | solve | symm; apply _root_.continuousLinearFunctionalOnStrongDual_eq_evalAtPoint <;> assumption

#print axioms recovered_4

lemma recovered_5
    {f : E → ℝ} (hf : ConvexOn ℝ Set.univ f) (x : E) :
    IsCompact (subdifferentialAt f x) := by
  first
  | exact _root_.isCompact_subdifferentialAt_of_convexOn
  | exact _root_.isCompact_subdifferentialAt_of_convexOn (f := f) (hf := hf) (x := x)
  | solve | apply _root_.isCompact_subdifferentialAt_of_convexOn <;> assumption
  | solve | symm; apply _root_.isCompact_subdifferentialAt_of_convexOn <;> assumption

#print axioms recovered_5

lemma recovered_6
    {A B : Set (StrongDual ℝ E)} (hA_nonempty : A.Nonempty) (hA_compact : IsCompact A)
    (hA_convex : Convex ℝ A) (hB_nonempty : B.Nonempty) (hB_compact : IsCompact B)
    (hB_convex : Convex ℝ B)
    (hσ : ∀ d : E,
      support_function A (ContinuousLinearMap.apply ℝ ℝ d) =
        support_function B (ContinuousLinearMap.apply ℝ ℝ d)) :
    A = B := by
  first
  | exact _root_.eq_of_supportFunction_eq_forall_evalPoint
  | exact _root_.eq_of_supportFunction_eq_forall_evalPoint (A := A) (B := B) (hA_nonempty := hA_nonempty) (hA_compact := hA_compact) (hA_convex := hA_convex) (hB_nonempty := hB_nonempty) (hB_compact := hB_compact) (hB_convex := hB_convex) (hσ := hσ)
  | solve | apply _root_.eq_of_supportFunction_eq_forall_evalPoint <;> assumption
  | solve | symm; apply _root_.eq_of_supportFunction_eq_forall_evalPoint <;> assumption

#print axioms recovered_6

theorem recovered_7
    (hf : ConvexOn ℝ Set.univ f) (hg : ConvexOn ℝ Set.univ g) (hg_mono : Monotone g)
    (hg_diff : DifferentiableAt ℝ g (f x)) :
    subdifferentialAt (g ∘ f) x = (deriv g (f x)) • subdifferentialAt f x := by
  first
  | exact _root_.subdifferentialAt_comp_eq_smul_subdifferentialAt
  | exact _root_.subdifferentialAt_comp_eq_smul_subdifferentialAt (hf := hf) (hg := hg) (hg_mono := hg_mono) (hg_diff := hg_diff)
  | solve | apply _root_.subdifferentialAt_comp_eq_smul_subdifferentialAt <;> assumption
  | solve | symm; apply _root_.subdifferentialAt_comp_eq_smul_subdifferentialAt <;> assumption

#print axioms recovered_7

theorem recovered_8
    (a : ℝ) (ha : 0 ≤ a) (hf : ConvexOn ℝ Set.univ f) :
    subdifferentialAt (fun y ↦ a * f y) x = a • subdifferentialAt f x := by
  first
  | exact _root_.subdifferentialAt_const_mul_eq_smul_subdifferentialAt
  | exact _root_.subdifferentialAt_const_mul_eq_smul_subdifferentialAt (a := a) (ha := ha) (hf := hf)
  | solve | apply _root_.subdifferentialAt_const_mul_eq_smul_subdifferentialAt <;> assumption
  | solve | symm; apply _root_.subdifferentialAt_const_mul_eq_smul_subdifferentialAt <;> assumption

#print axioms recovered_8
end



end Recovery_F_d9ba9d4476ca59b087948b22
