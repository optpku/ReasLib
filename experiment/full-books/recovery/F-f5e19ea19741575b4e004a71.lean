import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap04.Proposition_4_15
import ReasLib.Analysis.Real.ExtendedSupInf
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_f5e19ea19741575b4e004a71





-- Declarations for this item will be appended below by the statement pipeline.

open Matrix
open scoped BigOperators

noncomputable section

/- Proposition 4.15 is `source-facing`: the textbook barrier on `ℝ^n` is the finite separable sum
of the scalar Chapter 4 owner `negative_log_barrier`. The `core/canonical` Fenchel owner is
`conjugate_function`, and the relevant `bridge/view` owner is
`conjugate_function_separable_sum_eq_sum_conjugate_function`. The positive-orthant description is
therefore derived API, and the finite-sum formula is stated directly on the textbook coordinate
space `Fin n → ℝ`. -/

section

variable {n : ℕ}

local notation "E" => Fin n → ℝ

/-  The coordinatewise negative-log barrier on `ℝ^n`, modeled as `Fin n → ℝ`, obtained by summing
the scalar barrier `negative_log_barrier` over the coordinates. -/

def recovered_0 (n : ℕ) : (Fin n → ℝ) → EReal :=
  fun x ↦ ∑ i, negative_log_barrier (x i)

/-  Helper for Proposition 4.15: coercing a finite real sum into `EReal` agrees with summing the
coerced real terms. -/

example : @recovered_0 = @_root_.sum_negative_log_barrier := rfl
#print axioms recovered_0

lemma recovered_1 {α : Type*} (s : Finset α) (φ : α → ℝ) :
    ((s.sum φ : ℝ) : EReal) = s.sum (fun i ↦ ((φ i : ℝ) : EReal)) := by
  first
  | exact _root_.ereal_coe_finset_sum
  | exact _root_.ereal_coe_finset_sum (α := α) (s := s) (φ := φ)
  | solve | apply _root_.ereal_coe_finset_sum <;> assumption

#print axioms recovered_1

lemma recovered_2 :
    IsProperExtendedRealFunction negative_log_barrier := by
  first
  | exact _root_.isProperExtendedRealFunction_negative_log_barrier
  | solve | apply _root_.isProperExtendedRealFunction_negative_log_barrier <;> assumption

#print axioms recovered_2

lemma recovered_3 (y : ℝ) :
    LinearMap.toSpanSingleton ℝ ℝ y = (InnerProductSpace.toDualMap ℝ ℝ y : Module.Dual ℝ ℝ) := by
  first
  | exact _root_.toSpanSingletonReal_eq_toDualMap
  | exact _root_.toSpanSingletonReal_eq_toDualMap (y := y)
  | solve | apply _root_.toSpanSingletonReal_eq_toDualMap <;> assumption

#print axioms recovered_3

theorem recovered_4 (x : E) :
    sum_negative_log_barrier n x =
      if ∀ i : Fin n, 0 < x i then ((-∑ i : Fin n, Real.log (x i) : ℝ) : EReal) else ⊤ := by
  first
  | exact _root_.sum_negative_log_barrier_apply
  | exact _root_.sum_negative_log_barrier_apply (x := x)
  | solve | apply _root_.sum_negative_log_barrier_apply <;> assumption

#print axioms recovered_4

@[simp] theorem recovered_5
    {x : E} (hx : x ∈ positiveOrthant n) :
    sum_negative_log_barrier n x = ((-∑ i : Fin n, Real.log (x i) : ℝ) : EReal) := by
  first
  | exact _root_.sum_negative_log_barrier_of_mem_positiveOrthant
  | exact _root_.sum_negative_log_barrier_of_mem_positiveOrthant (x := x) (hx := hx)
  | solve | apply _root_.sum_negative_log_barrier_of_mem_positiveOrthant <;> assumption

#print axioms recovered_5

@[simp] theorem recovered_6
    {x : E} (hx : x ∉ positiveOrthant n) :
    sum_negative_log_barrier n x = (⊤ : EReal) := by
  first
  | exact _root_.sum_negative_log_barrier_of_not_mem_positiveOrthant
  | exact _root_.sum_negative_log_barrier_of_not_mem_positiveOrthant (x := x) (hx := hx)
  | solve | apply _root_.sum_negative_log_barrier_of_not_mem_positiveOrthant <;> assumption

#print axioms recovered_6

lemma recovered_7 (y : E) :
    (∑ i : Fin n, if y i < 0 then ((-1 - Real.log (-y i) : ℝ) : EReal) else ⊤) =
      if ∀ i : Fin n, y i < 0 then
        ((-(n : ℝ) - ∑ i : Fin n, Real.log (-y i) : ℝ) : EReal)
      else ⊤ := by
  first
  | exact _root_.sum_negative_log_barrier_scalar_conjugates
  | exact _root_.sum_negative_log_barrier_scalar_conjugates (y := y)
  | solve | apply _root_.sum_negative_log_barrier_scalar_conjugates <;> assumption

#print axioms recovered_7

theorem recovered_8
    (y : E) :
    conjugate_function (sum_negative_log_barrier n) (dotProductEquiv ℝ (Fin n) y) =
      if ∀ i : Fin n, y i < 0 then
        ((-(n : ℝ) - ∑ i : Fin n, Real.log (-y i) : ℝ) : EReal)
      else ⊤ := by
  first
  | exact _root_.sum_negative_log_barrier_conjugate_eq
  | exact _root_.sum_negative_log_barrier_conjugate_eq (y := y)
  | solve | apply _root_.sum_negative_log_barrier_conjugate_eq <;> assumption

#print axioms recovered_8
end


end


end Recovery_F_f5e19ea19741575b4e004a71
