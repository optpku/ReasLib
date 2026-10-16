import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap04.Proposition_4_7
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_c3581a25ebf3aff0b77da451



-- Declarations for this item will be appended below by the statement pipeline.

universe u

section

variable {E : Type u} [AddCommGroup E] [Module ℝ E]

/-  Helper for Proposition 4.7: multiplying by a positive real scalar preserves suprema of
`EReal` ranges. -/

lemma recovered_0 {ι : Sort*} (α : ℝ) (hα : 0 < α) (φ : ι → EReal) :
    sSup (Set.range fun i ↦ (α : EReal) * φ i) = (α : EReal) * sSup (Set.range φ) := by
  first
  | exact _root_.erealPosMul_sSup_range
  | exact _root_.erealPosMul_sSup_range (ι := ι) (α := α) (hα := hα) (φ := φ)
  | solve | apply _root_.erealPosMul_sSup_range <;> assumption

#print axioms recovered_0

lemma recovered_1 (α : ℝ) (hα : 0 < α) (a b : EReal) :
    (α : EReal) * (a - b) = (α : EReal) * a - (α : EReal) * b := by
  first
  | exact _root_.erealPosMul_sub
  | exact _root_.erealPosMul_sub (α := α) (hα := hα) (a := a) (b := b)
  | solve | apply _root_.erealPosMul_sub <;> assumption

#print axioms recovered_1

lemma recovered_2
    (α : ℝ) (hα : 0 < α) (y : Module.Dual ℝ E) (x : E) :
    (y x : EReal) = (α : EReal) * ((((1 / α) • y) x : ℝ) : EReal) := by
  first
  | exact _root_.erealDualPairing_eq_posMul_invSmulPairing
  | exact _root_.erealDualPairing_eq_posMul_invSmulPairing (α := α) (hα := hα) (y := y) (x := x)
  | solve | apply _root_.erealDualPairing_eq_posMul_invSmulPairing <;> assumption

#print axioms recovered_2

lemma recovered_3
    (α : ℝ) (y : Module.Dual ℝ E) (x : E) :
    (y (α • x) : EReal) = (α : EReal) * (y x : EReal) := by
  first
  | exact _root_.erealDualPairing_smul_eq_posMulPairing
  | exact _root_.erealDualPairing_smul_eq_posMulPairing (α := α) (y := y) (x := x)
  | solve | apply _root_.erealDualPairing_smul_eq_posMulPairing <;> assumption

#print axioms recovered_3

lemma recovered_4 (α : ℝ) (hα0 : α ≠ 0) (ψ : E → EReal) :
    Set.range (fun x : E ↦ ψ ((1 / α) • x)) = Set.range ψ := by
  first
  | exact _root_.range_comp_invSmul
  | exact _root_.range_comp_invSmul (α := α) (hα0 := hα0) (ψ := ψ)
  | solve | apply _root_.range_comp_invSmul <;> assumption

#print axioms recovered_4

theorem recovered_5
    (f : E → EReal) (α : ℝ) (hα : 0 < α) :
    conjugate_function (fun x ↦ (α : EReal) * f x) =
      fun y ↦ (α : EReal) * conjugate_function f ((1 / α) • y) := by
  first
  | exact _root_.conjugate_function_pos_real_mul
  | exact _root_.conjugate_function_pos_real_mul (f := f) (α := α) (hα := hα)
  | solve | apply _root_.conjugate_function_pos_real_mul <;> assumption

#print axioms recovered_5

theorem recovered_6
    (f : E → EReal) (α : ℝ) (hα : 0 < α) :
    conjugate_function (fun x ↦ (α : EReal) * f ((1 / α) • x)) =
      fun y ↦ (α : EReal) * conjugate_function f y := by
  first
  | exact _root_.conjugate_function_pos_real_precomp_inv_smul
  | exact _root_.conjugate_function_pos_real_precomp_inv_smul (f := f) (α := α) (hα := hα)
  | solve | apply _root_.conjugate_function_pos_real_precomp_inv_smul <;> assumption

#print axioms recovered_6

theorem recovered_7
    (f : E → EReal) (α : ℝ) (hα : 0 < α) :
    (conjugate_function (fun x ↦ (α : EReal) * f x) =
        fun y ↦ (α : EReal) * conjugate_function f ((1 / α) • y)) ∧
      (conjugate_function (fun x ↦ (α : EReal) * f ((1 / α) • x)) =
        fun y ↦ (α : EReal) * conjugate_function f y) := by
  first
  | exact _root_.conjugate_function_pos_real_scaling
  | exact _root_.conjugate_function_pos_real_scaling (f := f) (α := α) (hα := hα)
  | solve | apply _root_.conjugate_function_pos_real_scaling <;> assumption

#print axioms recovered_7
end

section

open InnerProductSpace (toDualMap)
open scoped Pointwise

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/- Proposition 4.7 remains `source-facing` on the algebraic-dual owner `conjugate_function`.
The two theorems below are `bridge/view` API for the primal-space notation `f∗`, so later
inner-product-space chapters can reuse the same scaling identities without rebuilding them from
`toDualMap`. -/
recall conjugate_function_primal

/-  Primal-space companion to Proposition 4.7 (1): on a real inner product space, the scaled
primal Fenchel conjugate `((α : EReal) • f)∗` is `y ↦ α * f∗((1 / α) • y)`. -/

theorem recovered_8
    (f : E → EReal) (α : ℝ) (hα : 0 < α) :
    (((α : EReal) • f)∗) = fun y ↦ (α : EReal) * (f∗) ((1 / α) • y) := by
  first
  | exact _root_.conjugate_function_primal_pos_real_mul
  | exact _root_.conjugate_function_primal_pos_real_mul (f := f) (α := α) (hα := hα)
  | solve | apply _root_.conjugate_function_primal_pos_real_mul <;> assumption

#print axioms recovered_8

theorem recovered_9
    (f : E → EReal) (α : ℝ) (hα : 0 < α) :
    ((fun x ↦ (α : EReal) * f ((1 / α) • x))∗) = fun y ↦ (α : EReal) * (f∗) y := by
  first
  | exact _root_.conjugate_function_primal_pos_real_precomp_inv_smul
  | exact _root_.conjugate_function_primal_pos_real_precomp_inv_smul (f := f) (α := α) (hα := hα)
  | solve | apply _root_.conjugate_function_primal_pos_real_precomp_inv_smul <;> assumption

#print axioms recovered_9
end



end Recovery_F_c3581a25ebf3aff0b77da451
