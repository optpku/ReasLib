import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Example_2_3
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_1d7319529bc86e3883e095f7




-- Declarations for this item will be appended below by the statement pipeline.

noncomputable section

/-  The Example 2.3 family takes the value `α` at `0`, agrees with the identity on `(0, 1]`, and
is `∞` elsewhere. -/

def recovered_0 (α : ℝ) : ℝ → EReal :=
  fun x ↦ (δ_ (Set.Icc (0 : ℝ) 1)) x + if x = 0 then (α : EReal) else x

/-  Evaluating `truncated_identity_with_origin_value α` gives the textbook piecewise formula:
inside `[0, 1]` the value is `α` at `0` and `x` on `(0, 1]`, while outside `[0, 1]` the value is
`∞`. -/

example : @recovered_0 = @_root_.truncated_identity_with_origin_value := rfl
#print axioms recovered_0

theorem recovered_1 (α x : ℝ) :
    truncated_identity_with_origin_value α x =
      if x ∈ Set.Icc (0 : ℝ) 1 then if x = 0 then (α : EReal) else x else ⊤ := by
  first
  | exact _root_.truncated_identity_with_origin_value_apply
  | exact _root_.truncated_identity_with_origin_value_apply (α := α) (x := x)
  | solve | apply _root_.truncated_identity_with_origin_value_apply <;> assumption

#print axioms recovered_1

@[simp] theorem recovered_2 (α : ℝ) :
    truncated_identity_with_origin_value α 0 = α := by
  first
  | exact _root_.truncated_identity_with_origin_value_zero
  | exact _root_.truncated_identity_with_origin_value_zero (α := α)
  | solve | apply _root_.truncated_identity_with_origin_value_zero <;> assumption

#print axioms recovered_2

theorem recovered_3 {α x : ℝ} (hx : x ∈ Set.Ioc (0 : ℝ) 1) :
    truncated_identity_with_origin_value α x = x := by
  first
  | exact _root_.truncated_identity_with_origin_value_of_mem_Ioc
  | exact _root_.truncated_identity_with_origin_value_of_mem_Ioc (α := α) (x := x) (hx := hx)
  | solve | apply _root_.truncated_identity_with_origin_value_of_mem_Ioc <;> assumption

#print axioms recovered_3

theorem recovered_4 {α x : ℝ}
    (hx : x ∉ Set.Icc (0 : ℝ) 1) :
    truncated_identity_with_origin_value α x = ⊤ := by
  first
  | exact _root_.truncated_identity_with_origin_value_of_not_mem_Icc
  | exact _root_.truncated_identity_with_origin_value_of_not_mem_Icc (α := α) (x := x) (hx := hx)
  | solve | apply _root_.truncated_identity_with_origin_value_of_not_mem_Icc <;> assumption

#print axioms recovered_4

theorem recovered_5 (α : ℝ) :
    effective_domain (truncated_identity_with_origin_value α) = Set.Icc (0 : ℝ) 1 := by
  first
  | exact _root_.truncated_identity_with_origin_value_effective_domain_eq
  | exact _root_.truncated_identity_with_origin_value_effective_domain_eq (α := α)
  | solve | apply _root_.truncated_identity_with_origin_value_effective_domain_eq <;> assumption

#print axioms recovered_5

@[simp] theorem recovered_6 {α x : ℝ} :
    x ∈ effective_domain (truncated_identity_with_origin_value α) ↔ x ∈ Set.Icc (0 : ℝ) 1 := by
  first
  | exact _root_.mem_effective_domain_truncated_identity_with_origin_value
  | exact _root_.mem_effective_domain_truncated_identity_with_origin_value (α := α) (x := x)
  | solve | apply _root_.mem_effective_domain_truncated_identity_with_origin_value <;> assumption

#print axioms recovered_6

theorem recovered_7 {α y : ℝ}
    (hy : y < 0) :
    (truncated_identity_with_origin_value α) ⁻¹' Set.Iic (y : EReal) =
      if α ≤ y then ({0} : Set ℝ) else ∅ := by
  first
  | exact _root_.preimage_Iic_truncated_identity_with_origin_value_of_lt_zero
  | exact _root_.preimage_Iic_truncated_identity_with_origin_value_of_lt_zero (α := α) (y := y) (hy := hy)
  | solve | apply _root_.preimage_Iic_truncated_identity_with_origin_value_of_lt_zero <;> assumption

#print axioms recovered_7

theorem recovered_8 {α y : ℝ}
    (_hy0 : 0 ≤ y) (hyα : y < α) (hy1 : y ≤ 1) :
    (truncated_identity_with_origin_value α) ⁻¹' Set.Iic (y : EReal) = Set.Ioc (0 : ℝ) y := by
  first
  | exact _root_.preimage_Iic_truncated_identity_with_origin_value_of_nonneg_lt
  | exact _root_.preimage_Iic_truncated_identity_with_origin_value_of_nonneg_lt (α := α) (y := y) (_hy0 := _hy0) (hyα := hyα) (hy1 := hy1)
  | solve | apply _root_.preimage_Iic_truncated_identity_with_origin_value_of_nonneg_lt <;> assumption

#print axioms recovered_8

theorem recovered_9 {α y : ℝ}
    (hα : α ≤ 0) (hy0 : 0 ≤ y) :
    (truncated_identity_with_origin_value α) ⁻¹' Set.Iic (y : EReal) =
      Set.Icc (0 : ℝ) (min y 1) := by
  first
  | exact _root_.preimage_Iic_truncated_identity_with_origin_value_of_nonneg
  | exact _root_.preimage_Iic_truncated_identity_with_origin_value_of_nonneg (α := α) (y := y) (hα := hα) (hy0 := hy0)
  | solve | apply _root_.preimage_Iic_truncated_identity_with_origin_value_of_nonneg <;> assumption

#print axioms recovered_9

theorem recovered_10 (α : ℝ) :
    Set.EqOn (truncated_identity_with_origin_value α)
      (Function.update (fun x : ℝ ↦ (x : EReal)) 0 α) (Set.Icc (0 : ℝ) 1) := by
  first
  | exact _root_.eqOn_truncated_identity_with_origin_value_update_Icc
  | exact _root_.eqOn_truncated_identity_with_origin_value_update_Icc (α := α)
  | solve | apply _root_.eqOn_truncated_identity_with_origin_value_update_Icc <;> assumption

#print axioms recovered_10

theorem recovered_11 (α : ℝ) :
    Filter.Tendsto (fun x : ℝ ↦ (x : EReal)) (nhdsWithin 0 (Set.Ioc (0 : ℝ) 1))
      (nhds (α : EReal)) ↔ α = 0 := by
  first
  | exact _root_.tendsto_update_identity_right_interval_iff
  | exact _root_.tendsto_update_identity_right_interval_iff (α := α)
  | solve | apply _root_.tendsto_update_identity_right_interval_iff <;> assumption

#print axioms recovered_11

theorem recovered_12 (α : ℝ) :
    LowerSemicontinuous (truncated_identity_with_origin_value α) ↔ α ≤ 0 := by
  first
  | exact _root_.truncated_identity_with_origin_value_lowerSemicontinuous_iff
  | exact _root_.truncated_identity_with_origin_value_lowerSemicontinuous_iff (α := α)
  | solve | apply _root_.truncated_identity_with_origin_value_lowerSemicontinuous_iff <;> assumption

#print axioms recovered_12

theorem recovered_13 (α : ℝ) :
    ContinuousOn (truncated_identity_with_origin_value α)
      (effective_domain (truncated_identity_with_origin_value α)) ↔ α = 0 := by
  first
  | exact _root_.truncated_identity_with_origin_value_continuousOn_effective_domain_iff
  | exact _root_.truncated_identity_with_origin_value_continuousOn_effective_domain_iff (α := α)
  | solve | apply _root_.truncated_identity_with_origin_value_continuousOn_effective_domain_iff <;> assumption

#print axioms recovered_13

theorem recovered_14 :
    LowerSemicontinuous (truncated_identity_with_origin_value (-(1 : ℝ) / 10)) ∧
      ¬ ContinuousOn (truncated_identity_with_origin_value (-(1 : ℝ) / 10))
        (effective_domain (truncated_identity_with_origin_value (-(1 : ℝ) / 10))) := by
  first
  | exact _root_.truncated_identity_with_origin_value_neg_tenth_closed_not_continuousOn
  | solve | apply _root_.truncated_identity_with_origin_value_neg_tenth_closed_not_continuousOn <;> assumption

#print axioms recovered_14
end



end Recovery_F_1d7319529bc86e3883e095f7
