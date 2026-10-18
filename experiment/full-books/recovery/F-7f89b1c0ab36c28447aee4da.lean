import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_51
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_7f89b1c0ab36c28447aee4da

open Lean Elab Term in
elab "recoveryPrivate% " key:str : term => do
  let env ← getEnv
  let requested := key.getString
  let some (name, _) := env.constants.toList.find? (fun (name, _) => name.toString == requested)
    | throwError "Private proof was not found"
  Lean.Meta.mkConstWithFreshMVarLevels name




                                                                               

open scoped BigOperators
open InnerProductSpace (toDualMap)
open WithLp (toLp)

noncomputable section

section

variable {ι : Type*} [Fintype ι]

local notation "E" => EuclideanSpace ℝ ι
local notation "unitWeights" => (fun _ : ι ↦ (1 : NNReal))
local notation "unitBox" => (fun _ : ι ↦ (1 : ENNReal))

                                                                                                
                                                                                                  
                                                        
                                                                                                 
               
                                                                                                
                                                                 
                                                                                             

                                                                                         

def recovered_0 (k : ℕ) (x : E) : ℝ :=
  sum_of_k_largest_values k (toLp 2 fun i ↦ |x i|)


example : @recovered_0 = @_root_.sum_k_largest_abs := rfl
#print axioms recovered_0
abbrev sum_k_largest_abs := @recovered_0
section

variable (k : ℕ)

local notation "C" => weighted_l1_box_constraint_set unitWeights unitBox (k : ℝ)

private theorem recovered_1 :
    (weighted_l1_box_constraint_set unitWeights unitBox (k : ℝ) : Set E).Nonempty := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_51.0.hC_nonempty")
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_51.0.hC_nonempty") <;> assumption

#print axioms recovered_1
abbrev hC_nonempty := @recovered_1

private theorem recovered_2 :
    IsClosed (weighted_l1_box_constraint_set unitWeights unitBox (k : ℝ) : Set E) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_51.0.hC_closed")
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_51.0.hC_closed") <;> assumption

#print axioms recovered_2
abbrev hC_closed := @recovered_2

private theorem recovered_3 :
    Convex ℝ (weighted_l1_box_constraint_set unitWeights unitBox (k : ℝ) : Set E) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_51.0.hC_convex")
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_51.0.hC_convex") <;> assumption

#print axioms recovered_3
abbrev hC_convex := @recovered_3

private def recovered_4 (y : E) : E :=
  (metricProjection C
    (hC_nonempty k)
    (hC_closed k)
    (hC_convex k)
    y : E)


example : @recovered_4 = @(recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_51.0.constraintProjectionPoint") := rfl
#print axioms recovered_4
abbrev constraintProjectionPoint := @recovered_4
local notation "P" => constraintProjectionPoint k

                                                                                              
                                                                                               
                    

private theorem recovered_5
    {n k : ℕ} (hk : k ≤ n) (b : Fin n → ℝ)
    (hb0 : ∀ j, 0 ≤ b j) (hb1 : ∀ j, b j ≤ 1)
    (hsum : ∑ j : Fin n, b j ≤ k) :
    ∃ c : Fin n → ℝ,
      (∑ j : Fin n, c j) = k ∧ ∀ j, 0 ≤ c j ∧ c j ≤ 1 ∧ b j ≤ c j := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_51.0.exists_capped_simplex_extension")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_51.0.exists_capped_simplex_extension") (n := n) (k := k) (hk := hk) (b := b) (hb0 := hb0) (hb1 := hb1) (hsum := hsum)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_51.0.exists_capped_simplex_extension") <;> assumption

#print axioms recovered_5
abbrev exists_capped_simplex_extension := @recovered_5

private theorem recovered_6
    (hk : Fintype.card ι ≤ k) (x : E) :
    sum_k_largest_abs k x = sum_k_largest_abs (Fintype.card ι) x := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_51.0.sum_k_largest_abs_stabilizes_above_card")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_51.0.sum_k_largest_abs_stabilizes_above_card") (hk := hk) (x := x)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_51.0.sum_k_largest_abs_stabilizes_above_card") <;> assumption

#print axioms recovered_6
abbrev sum_k_largest_abs_stabilizes_above_card := @recovered_6

private theorem recovered_7
    (hk : Fintype.card ι ≤ k) :
    (weighted_l1_box_constraint_set unitWeights unitBox (k : ℝ) : Set E) =
      weighted_l1_box_constraint_set unitWeights unitBox (Fintype.card ι : ℝ) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_51.0.unit_box_l1_constraint_stabilizes_above_card")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_51.0.unit_box_l1_constraint_stabilizes_above_card") (hk := hk)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_51.0.unit_box_l1_constraint_stabilizes_above_card") <;> assumption

#print axioms recovered_7
abbrev unit_box_l1_constraint_stabilizes_above_card := @recovered_7

private theorem recovered_8
    (hk : k ≤ Fintype.card ι) (x : E) :
    support_function C (toDualMap ℝ E x) ≤ (sum_k_largest_abs k x : EReal) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_51.0.support_function_constraint_set_le_sum_k_largest_abs_of_le_card")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_51.0.support_function_constraint_set_le_sum_k_largest_abs_of_le_card") (hk := hk) (x := x)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_51.0.support_function_constraint_set_le_sum_k_largest_abs_of_le_card") <;> assumption

#print axioms recovered_8
abbrev support_function_constraint_set_le_sum_k_largest_abs_of_le_card := @recovered_8

private theorem recovered_9
    (hk : k ≤ Fintype.card ι) (x : E) :
    (sum_k_largest_abs k x : EReal) ≤ support_function C (toDualMap ℝ E x) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_51.0.sum_k_largest_abs_le_support_function_constraint_set_of_le_card")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_51.0.sum_k_largest_abs_le_support_function_constraint_set_of_le_card") (hk := hk) (x := x)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_51.0.sum_k_largest_abs_le_support_function_constraint_set_of_le_card") <;> assumption

#print axioms recovered_9
abbrev sum_k_largest_abs_le_support_function_constraint_set_of_le_card := @recovered_9

private theorem recovered_10
    (hk : k ≤ Fintype.card ι) (x : E) :
    (sum_k_largest_abs k x : EReal) = support_function C (toDualMap ℝ E x) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_51.0.sum_k_largest_abs_eq_support_function_constraint_set_of_le_card")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_51.0.sum_k_largest_abs_eq_support_function_constraint_set_of_le_card") (hk := hk) (x := x)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_51.0.sum_k_largest_abs_eq_support_function_constraint_set_of_le_card") <;> assumption

#print axioms recovered_10
abbrev sum_k_largest_abs_eq_support_function_constraint_set_of_le_card := @recovered_10

theorem recovered_11
    (x : E) :
    (sum_k_largest_abs k x : EReal) = support_function C (toDualMap ℝ E x) := by
  first
  | exact _root_.sum_k_largest_abs_eq_support_function_constraint_set
  | exact _root_.sum_k_largest_abs_eq_support_function_constraint_set (x := x)
  | solve | apply _root_.sum_k_largest_abs_eq_support_function_constraint_set <;> assumption

#print axioms recovered_11
abbrev sum_k_largest_abs_eq_support_function_constraint_set := @recovered_11

theorem recovered_12
    (lam : ℝ) (hlam : 0 < lam) (x : E) :
    prox[fun y : E ↦ (lam : EReal) * (sum_k_largest_abs k y : EReal)] x =
      {x - lam • P (lam⁻¹ • x)} := by
  first
  | exact _root_.prox_sum_k_largest_abs_eq_singleton_sub_smul_metricProjection
  | exact _root_.prox_sum_k_largest_abs_eq_singleton_sub_smul_metricProjection (lam := lam) (hlam := hlam) (x := x)
  | solve | apply _root_.prox_sum_k_largest_abs_eq_singleton_sub_smul_metricProjection <;> assumption

#print axioms recovered_12
abbrev prox_sum_k_largest_abs_eq_singleton_sub_smul_metricProjection := @recovered_12
end

end


end


end Recovery_F_7f89b1c0ab36c28447aee4da
