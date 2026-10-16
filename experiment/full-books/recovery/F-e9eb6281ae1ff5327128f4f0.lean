import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Lemma_2_4
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_e9eb6281ae1ff5327128f4f0





-- Declarations for this item will be appended below by the statement pipeline.

open scoped Pointwise

universe u

section

variable {E : Type u} [AddCommGroup E] [Module ℝ E]

/-  Helper for Lemma 2.4: rewrite the support function as an indexed supremum over the subtype
`C`. -/

lemma recovered_0 (C : Set E) (y : Module.Dual ℝ E) :
    support_function C y = ⨆ x : C, ((y (x : E) : ℝ) : EReal) := by
  first
  | exact _root_.support_function_eq_iSup_subtype
  | exact _root_.support_function_eq_iSup_subtype (C := C) (y := y)
  | solve | apply _root_.support_function_eq_iSup_subtype <;> assumption

#print axioms recovered_0

lemma recovered_1 {ι : Sort*} (f : ι → EReal) {α : ℝ} (hα : 0 < α) :
    (α : EReal) * (⨆ i, f i) = ⨆ i, (α : EReal) * f i := by
  first
  | exact _root_.coe_pos_mul_iSup
  | exact _root_.coe_pos_mul_iSup (ι := ι) (f := f) (α := α) (hα := hα)
  | solve | apply _root_.coe_pos_mul_iSup <;> assumption

#print axioms recovered_1

lemma recovered_2 {ι : Sort*} {c : EReal} (hc_top : c ≠ ⊤) (hc_bot : c ≠ ⊥)
    (f : ι → EReal) :
    c + (⨆ i, f i) = ⨆ i, c + f i := by
  first
  | exact _root_.ereal_const_add_iSup
  | exact _root_.ereal_const_add_iSup (ι := ι) (c := c) (hc_top := hc_top) (hc_bot := hc_bot) (f := f)
  | solve | apply _root_.ereal_const_add_iSup <;> assumption

#print axioms recovered_2

lemma recovered_3 {ι : Sort*} (f : ι → EReal) {c : EReal}
    (hSup_bot : (⨆ i, f i) ≠ ⊥) (hc_bot : c ≠ ⊥) :
    (⨆ i, f i) + c = ⨆ i, f i + c := by
  first
  | exact _root_.ereal_iSup_add_const
  | exact _root_.ereal_iSup_add_const (ι := ι) (f := f) (c := c) (hSup_bot := hSup_bot) (hc_bot := hc_bot)
  | solve | apply _root_.ereal_iSup_add_const <;> assumption

#print axioms recovered_3

lemma recovered_4
    (C : Set E) (y : Module.Dual ℝ E) (α : ℝ) :
    support_function (α • C) y = support_function C (α • y) := by
  first
  | exact _root_.support_function_smul_set_eq_support_function_smul_dual
  | exact _root_.support_function_smul_set_eq_support_function_smul_dual (C := C) (y := y) (α := α)
  | solve | apply _root_.support_function_smul_set_eq_support_function_smul_dual <;> assumption

#print axioms recovered_4

theorem recovered_5
    (C : Set E) (hC : C.Nonempty) (y : Module.Dual ℝ E) {α : ℝ} (hα : 0 ≤ α) :
    (σ_ C) (α • y) = (α : EReal) * (σ_ C) y := by
  first
  | exact _root_.support_function_nonneg_smul_dual
  | exact _root_.support_function_nonneg_smul_dual (C := C) (hC := hC) (y := y) (α := α) (hα := hα)
  | solve | apply _root_.support_function_nonneg_smul_dual <;> assumption

#print axioms recovered_5

theorem recovered_6
    (C : Set E) (y₁ y₂ : Module.Dual ℝ E) :
    (σ_ C) (y₁ + y₂) ≤ (σ_ C) y₁ + (σ_ C) y₂ := by
  first
  | exact _root_.support_function_add_le
  | exact _root_.support_function_add_le (C := C) (y₁ := y₁) (y₂ := y₂)
  | solve | apply _root_.support_function_add_le <;> assumption

#print axioms recovered_6

theorem recovered_7
    (C : Set E) (hC : C.Nonempty) (y : Module.Dual ℝ E) {α : ℝ} (hα : 0 ≤ α) :
    (σ_ (α • C)) y = (α : EReal) * (σ_ C) y := by
  first
  | exact _root_.support_function_smul_set
  | exact _root_.support_function_smul_set (C := C) (hC := hC) (y := y) (α := α) (hα := hα)
  | solve | apply _root_.support_function_smul_set <;> assumption

#print axioms recovered_7

theorem recovered_8
    (C : Set E) (hC : C.Nonempty) {α : ℝ} (hα : 0 ≤ α) :
    σ_ (α • C) = (α : EReal) • σ_ C := by
  first
  | exact _root_.support_function_smul_set_eq_smul
  | exact _root_.support_function_smul_set_eq_smul (C := C) (hC := hC) (α := α) (hα := hα)
  | solve | apply _root_.support_function_smul_set_eq_smul <;> assumption

#print axioms recovered_8

theorem recovered_9
    (A B : Set E) (y : Module.Dual ℝ E) :
    (σ_ (A + B)) y = (σ_ A) y + (σ_ B) y := by
  first
  | exact _root_.support_function_minkowski_sum
  | exact _root_.support_function_minkowski_sum (A := A) (B := B) (y := y)
  | solve | apply _root_.support_function_minkowski_sum <;> assumption

#print axioms recovered_9

theorem recovered_10 (A B : Set E) :
    σ_ (A + B) = σ_ A + σ_ B := by
  first
  | exact _root_.support_function_minkowski_sum_eq_add
  | exact _root_.support_function_minkowski_sum_eq_add (A := A) (B := B)
  | solve | apply _root_.support_function_minkowski_sum_eq_add <;> assumption

#print axioms recovered_10
end



end Recovery_F_e9eb6281ae1ff5327128f4f0
