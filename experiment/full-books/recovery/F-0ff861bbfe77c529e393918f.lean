import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap09.Text_9_6
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Proposition_3_35
import FirstOrderMethodsOptimization_Beck_2017.Chap04.Proposition_4_14
import FirstOrderMethodsOptimization_Beck_2017.Chap04.Proposition_4_16
import FirstOrderMethodsOptimization_Beck_2017.Chap09.Definition_9_2
import FirstOrderMethodsOptimization_Beck_2017.Chap09.Definition_9_3
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_0ff861bbfe77c529e393918f

open Lean Elab Term in
elab "recoveryPrivate% " key:str : term => do
  let env ← getEnv
  let requested := key.getString
  let some (name, _) := env.constants.toList.find? (fun (name, _) => name.toString == requested)
    | throwError "Private proof was not found"
  Lean.Meta.mkConstWithFreshMVarLevels name









                                                                               

open scoped BigOperators Gradient

noncomputable section

section

variable {n : ℕ}

local notation "Δ" => stdSimplex ℝ (Fin n)
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "Δ₂" => (Set.preimage (WithLp.ofLp : E → Fin n → ℝ) Δ : Set E)

                                                                                                 
                                                                                      
                                                                                         
                                                                                               
                                                                                          
                                                                                                
  

                                                                                      
                                          
                                                                      
                                                                                               
           

theorem recovered_0
    (x g y : Fin n → ℝ) (t : ℝ) :
    entropy_linear_objective (fun i ↦ Real.log (x i) + 1 - t * g i) y =
      ∑ i, (t * g i - Real.log (x i) - 1) * y i + ∑ i, y i * Real.log (y i) := by
  first
  | exact _root_.entropy_linear_objective_log_add_one_sub_smul_apply
  | exact _root_.entropy_linear_objective_log_add_one_sub_smul_apply (x := x) (g := g) (y := y) (t := t)
  | solve | apply _root_.entropy_linear_objective_log_add_one_sub_smul_apply <;> assumption
  | solve | symm; apply _root_.entropy_linear_objective_log_add_one_sub_smul_apply <;> assumption

#print axioms recovered_0

theorem recovered_1
    (x g : Fin n → ℝ) (t : ℝ) (hx_pos : ∀ i, 0 < x i) (i : Fin n) :
    softmax_point (fun j ↦ Real.log (x j) - t * g j) i =
      x i * Real.exp (-t * g i) / ∑ j, x j * Real.exp (-t * g j) := by
  first
  | exact _root_.softmax_point_log_sub_smul_apply
  | exact _root_.softmax_point_log_sub_smul_apply (x := x) (g := g) (t := t) (hx_pos := hx_pos) (i := i)
  | solve | apply _root_.softmax_point_log_sub_smul_apply <;> assumption
  | solve | symm; apply _root_.softmax_point_log_sub_smul_apply <;> assumption

#print axioms recovered_1

lemma recovered_2 (a : Fin n → ℝ) (y : E) :
    inner ℝ (WithLp.toLp 2 a) y = ∑ i, a i * y i := by
  first
  | exact _root_.inner_toLp_eq_sum_mul
  | exact _root_.inner_toLp_eq_sum_mul (a := a) (y := y)
  | solve | apply _root_.inner_toLp_eq_sum_mul <;> assumption
  | solve | symm; apply _root_.inner_toLp_eq_sum_mul <;> assumption

#print axioms recovered_2

lemma recovered_3 (a : Fin n → ℝ) :
    (InnerProductSpace.toDual ℝ E) (WithLp.toLp 2 a) =
      ∑ i, a i •
        (show E →L[ℝ] ℝ from EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n) i) := by
  first
  | exact _root_.toDual_toLp_eq_sum_proj
  | exact _root_.toDual_toLp_eq_sum_proj (a := a)
  | solve | apply _root_.toDual_toLp_eq_sum_proj <;> assumption
  | solve | symm; apply _root_.toDual_toLp_eq_sum_proj <;> assumption

#print axioms recovered_3

private lemma recovered_4 (s : Finset (Fin n)) (r : Fin n → ℝ) :
    ((s.sum fun i ↦ r i : ℝ) : EReal) = s.sum fun i ↦ (((r i : ℝ)) : EReal) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap09.Text_9_6.0.ereal_coe_finset_sum")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap09.Text_9_6.0.ereal_coe_finset_sum") (s := s) (r := r)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap09.Text_9_6.0.ereal_coe_finset_sum") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap09.Text_9_6.0.ereal_coe_finset_sum") <;> assumption

#print axioms recovered_4

lemma recovered_5
    (x : E) (hx_nonneg : ∀ i, 0 ≤ x i) :
    negative_entropy_function n x = (((∑ i, x i * Real.log (x i) : ℝ)) : EReal) := by
  first
  | exact _root_.negativeEntropyFunction_eq_coe_sum_mul_log_of_nonneg
  | exact _root_.negativeEntropyFunction_eq_coe_sum_mul_log_of_nonneg (x := x) (hx_nonneg := hx_nonneg)
  | solve | apply _root_.negativeEntropyFunction_eq_coe_sum_mul_log_of_nonneg <;> assumption
  | solve | symm; apply _root_.negativeEntropyFunction_eq_coe_sum_mul_log_of_nonneg <;> assumption

#print axioms recovered_5

lemma recovered_6
    (x : E) (hx_nonneg : ∀ i, 0 ≤ x i) :
    (negative_entropy_function n x).toReal = ∑ i, x i * Real.log (x i) := by
  first
  | exact _root_.negativeEntropyToReal_eq_sum_mul_log_of_nonneg
  | exact _root_.negativeEntropyToReal_eq_sum_mul_log_of_nonneg (x := x) (hx_nonneg := hx_nonneg)
  | solve | apply _root_.negativeEntropyToReal_eq_sum_mul_log_of_nonneg <;> assumption
  | solve | symm; apply _root_.negativeEntropyToReal_eq_sum_mul_log_of_nonneg <;> assumption

#print axioms recovered_6

lemma recovered_7
    (x : E) (hx : x ∈ Δ₂) :
    (negative_entropy_function n x).toReal = ∑ i, x i * Real.log (x i) := by
  first
  | exact _root_.negativeEntropyToReal_eq_sum_mul_log_of_memDelta₂
  | exact _root_.negativeEntropyToReal_eq_sum_mul_log_of_memDelta₂ (x := x) (hx := hx)
  | solve | apply _root_.negativeEntropyToReal_eq_sum_mul_log_of_memDelta₂ <;> assumption
  | solve | symm; apply _root_.negativeEntropyToReal_eq_sum_mul_log_of_memDelta₂ <;> assumption

#print axioms recovered_7

lemma recovered_8
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s : ℝ ↦ (negative_entropy_scalar s).toReal) (Real.log t + 1) t := by
  first
  | exact _root_.hasDerivAt_negativeEntropyScalar_toReal_of_pos
  | exact _root_.hasDerivAt_negativeEntropyScalar_toReal_of_pos (t := t) (ht := ht)
  | solve | apply _root_.hasDerivAt_negativeEntropyScalar_toReal_of_pos <;> assumption
  | solve | symm; apply _root_.hasDerivAt_negativeEntropyScalar_toReal_of_pos <;> assumption

#print axioms recovered_8

lemma recovered_9
    (x : E) (hx_pos : ∀ i, 0 < x i) :
    ∀ᶠ z : E in nhds x, ∀ i : Fin n, 0 < z i := by
  first
  | exact _root_.eventually_pos_coords_of_pos
  | exact _root_.eventually_pos_coords_of_pos (x := x) (hx_pos := hx_pos)
  | solve | apply _root_.eventually_pos_coords_of_pos <;> assumption
  | solve | symm; apply _root_.eventually_pos_coords_of_pos <;> assumption

#print axioms recovered_9

lemma recovered_10
    (x : E) (hx_pos : ∀ i, 0 < x i) :
    HasFDerivAt
      (fun z : E ↦ ∑ i, z i * Real.log (z i))
      ((InnerProductSpace.toDual ℝ E) (WithLp.toLp 2 (fun i ↦ Real.log (x i) + 1))) x := by
  first
  | exact _root_.hasFDerivAt_entropySum_of_pos
  | exact _root_.hasFDerivAt_entropySum_of_pos (x := x) (hx_pos := hx_pos)
  | solve | apply _root_.hasFDerivAt_entropySum_of_pos <;> assumption
  | solve | symm; apply _root_.hasFDerivAt_entropySum_of_pos <;> assumption

#print axioms recovered_10

lemma recovered_11
    (x : E) (hx_pos : ∀ i, 0 < x i) (i : Fin n) :
    ∇ (fun z : E ↦ (negative_entropy_function n z).toReal) x i = Real.log (x i) + 1 := by
  first
  | exact _root_.gradient_negativeEntropyToReal_apply
  | exact _root_.gradient_negativeEntropyToReal_apply (x := x) (hx_pos := hx_pos) (i := i)
  | solve | apply _root_.gradient_negativeEntropyToReal_apply <;> assumption
  | solve | symm; apply _root_.gradient_negativeEntropyToReal_apply <;> assumption

#print axioms recovered_11

lemma recovered_12
    (x y : E) (hx : x ∈ Δ₂) (hy : y ∈ Δ₂) (hy_pos : ∀ i, 0 < y i) :
    B[negative_entropy_function n] x y =
      (negative_entropy_function n x).toReal -
        (negative_entropy_function n y).toReal -
        ∑ i, (Real.log (y i) + 1) * (x i - y i) := by
  first
  | exact _root_.negativeEntropyBregman_eq_entropyGradientForm
  | exact _root_.negativeEntropyBregman_eq_entropyGradientForm (x := x) (y := y) (hx := hx) (hy := hy) (hy_pos := hy_pos)
  | solve | apply _root_.negativeEntropyBregman_eq_entropyGradientForm <;> assumption
  | solve | symm; apply _root_.negativeEntropyBregman_eq_entropyGradientForm <;> assumption

#print axioms recovered_12

lemma recovered_13
    (x y : E) (hx : x ∈ Δ₂) (hy : y ∈ Δ₂) (hy_pos : ∀ i, 0 < y i) :
    (negative_entropy_function n x).toReal -
      (negative_entropy_function n y).toReal -
      ∑ i, (Real.log (y i) + 1) * (x i - y i) =
      ∑ i, x i * Real.log (x i / y i) + (∑ i, y i) - (∑ i, x i) := by
  first
  | exact _root_.entropyGradientForm_eq_klPlusMassDifference
  | exact _root_.entropyGradientForm_eq_klPlusMassDifference (x := x) (y := y) (hx := hx) (hy := hy) (hy_pos := hy_pos)
  | solve | apply _root_.entropyGradientForm_eq_klPlusMassDifference <;> assumption
  | solve | symm; apply _root_.entropyGradientForm_eq_klPlusMassDifference <;> assumption

#print axioms recovered_13

theorem recovered_14
    (x g y : E) (t : ℝ)
    (hx : x ∈ Δ₂) (hx_pos : ∀ i, 0 < x i) (hy : y ∈ Δ₂) :
    mirror_descent_update_objective
        (fun z : E ↦ (negative_entropy_function n z).toReal) x g t y =
      entropy_linear_objective (fun i ↦ Real.log (x i) + 1 - t * g i) y := by
  first
  | exact _root_.mirror_descent_objective_eq_entropy_linear
  | exact _root_.mirror_descent_objective_eq_entropy_linear (x := x) (g := g) (y := y) (t := t) (hx := hx) (hx_pos := hx_pos) (hy := hy)
  | solve | apply _root_.mirror_descent_objective_eq_entropy_linear <;> assumption
  | solve | symm; apply _root_.mirror_descent_objective_eq_entropy_linear <;> assumption

#print axioms recovered_14

theorem recovered_15
    (x y : E) (hx : x ∈ Δ₂) (hy : y ∈ Δ₂) (hy_pos : ∀ i, 0 < y i) :
    B[negative_entropy_function n] x y =
      ∑ i, x i * Real.log (x i / y i) := by
  first
  | exact _root_.negative_entropy_bregman_eq_kullbackLeibler
  | exact _root_.negative_entropy_bregman_eq_kullbackLeibler (x := x) (y := y) (hx := hx) (hy := hy) (hy_pos := hy_pos)
  | solve | apply _root_.negative_entropy_bregman_eq_kullbackLeibler <;> assumption
  | solve | symm; apply _root_.negative_entropy_bregman_eq_kullbackLeibler <;> assumption

#print axioms recovered_15

theorem recovered_16
    (x y : E) (hx : x ∈ Δ₂) (hy : y ∈ Δ₂) (hy_pos : ∀ i, 0 < y i) :
    (negative_entropy_function n x).toReal -
      (negative_entropy_function n y).toReal -
      ∑ i, (Real.log (y i) + 1) * (x i - y i) =
      ∑ i, x i * Real.log (x i / y i) := by
  first
  | exact _root_.negative_entropy_bregman_eq_kullbackLeibler_expanded
  | exact _root_.negative_entropy_bregman_eq_kullbackLeibler_expanded (x := x) (y := y) (hx := hx) (hy := hy) (hy_pos := hy_pos)
  | solve | apply _root_.negative_entropy_bregman_eq_kullbackLeibler_expanded <;> assumption
  | solve | symm; apply _root_.negative_entropy_bregman_eq_kullbackLeibler_expanded <;> assumption

#print axioms recovered_16

theorem recovered_17
    (x g xNext : E) (t : ℝ)
    (hx : x ∈ Δ₂) (hx_pos : ∀ i, 0 < x i) :
    xNext ∈ Δ₂ ∧
      IsMinOn
        (mirror_descent_update_objective
          (fun z : E ↦ (negative_entropy_function n z).toReal) x g t) Δ₂ xNext ↔
      xNext.ofLp = softmax_point (fun i ↦ Real.log (x i) - t * g i) := by
  first
  | exact _root_.mirror_descent_step_eq_exponentiated_gradient
  | exact _root_.mirror_descent_step_eq_exponentiated_gradient (x := x) (g := g) (xNext := xNext) (t := t) (hx := hx) (hx_pos := hx_pos)
  | solve | apply _root_.mirror_descent_step_eq_exponentiated_gradient <;> assumption
  | solve | symm; apply _root_.mirror_descent_step_eq_exponentiated_gradient <;> assumption

#print axioms recovered_17
end


end


end Recovery_F_0ff861bbfe77c529e393918f
