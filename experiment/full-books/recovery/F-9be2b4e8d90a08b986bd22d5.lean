import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap04.Proposition_4_21
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_9be2b4e8d90a08b986bd22d5






-- Declarations for this item will be appended below by the statement pipeline.

noncomputable section

universe u

section

variable {E : Type u} [NormedAddCommGroup E]

/-  The function `x ↦ √(α² + ‖x‖²)`, regarded as an `EReal`-valued function so it can be fed to
the chapter owner `conjugate_function`. -/

def recovered_0 (α : ℝ) : E → EReal :=
  fun x ↦ ((Real.sqrt (α ^ (2 : ℕ) + ‖x‖ ^ (2 : ℕ)) : ℝ) : EReal)

-- Proof sketch: unfold `sqrt_alpha_sq_add_norm_sq_function`; the statement is exactly its defining
-- formula.
/-  Evaluating `sqrt_alpha_sq_add_norm_sq_function α` at `x` gives the `EReal` lift of
`√(α² + ‖x‖²)`. -/

example : @recovered_0 = @_root_.sqrt_alpha_sq_add_norm_sq_function := rfl
#print axioms recovered_0

theorem recovered_1 (α : ℝ) (x : E) :
    sqrt_alpha_sq_add_norm_sq_function α x =
      ((Real.sqrt (α ^ (2 : ℕ) + ‖x‖ ^ (2 : ℕ)) : ℝ) : EReal) := by
  first
  | exact _root_.sqrt_alpha_sq_add_norm_sq_function_apply
  | exact _root_.sqrt_alpha_sq_add_norm_sq_function_apply (α := α) (x := x)
  | solve | apply _root_.sqrt_alpha_sq_add_norm_sq_function_apply <;> assumption

#print axioms recovered_1

@[simp] theorem recovered_2 (α : ℝ) (x : E) :
    (sqrt_alpha_sq_add_norm_sq_function α x).toReal =
      Real.sqrt (α ^ (2 : ℕ) + ‖x‖ ^ (2 : ℕ)) := by
  first
  | exact _root_.sqrt_alpha_sq_add_norm_sq_function_toReal
  | exact _root_.sqrt_alpha_sq_add_norm_sq_function_toReal (α := α) (x := x)
  | solve | apply _root_.sqrt_alpha_sq_add_norm_sq_function_toReal <;> assumption

#print axioms recovered_2
end

section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/- Proposition 4.21 is `source-facing` in the chapter conjugacy API. The owner abstractions for
the conjugate and the dual norm already live upstream as `conjugate_function` and `dualNorm`, so
the only primitive data local to this file are the specific model function
`x ↦ √(α² + ‖x‖²)` and the source-facing conjugacy formula for that function. -/
recall conjugate_function
recall dualNorm

omit [FiniteDimensional ℝ E] in
-- Proof sketch: factor `α²` out of the radical and use `α > 0` to rewrite `√(α²)` as `α`.
/-  For `α > 0`, evaluating `sqrt_alpha_sq_add_norm_sq_function α` at `x` is the same as
evaluating the unit profile `sqrt_alpha_sq_add_norm_sq_function 1` at `(1 / α) • x` and then
scaling by `α`. -/

theorem recovered_3
    (α : ℝ) (hα : 0 < α) (x : E) :
    sqrt_alpha_sq_add_norm_sq_function α x =
      (α : EReal) * sqrt_alpha_sq_add_norm_sq_function 1 ((1 / α) • x) := by
  first
  | exact _root_.sqrt_alpha_sq_add_norm_sq_function_eq_pos_real_mul_precomp_inv_smul
  | exact _root_.sqrt_alpha_sq_add_norm_sq_function_eq_pos_real_mul_precomp_inv_smul (α := α) (hα := hα) (x := x)
  | solve | apply _root_.sqrt_alpha_sq_add_norm_sq_function_eq_pos_real_mul_precomp_inv_smul <;> assumption

#print axioms recovered_3

lemma recovered_4
    (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s < 1) :
    let r := s / Real.sqrt (1 - s ^ (2 : ℕ))
    s * r - Real.sqrt (1 + r ^ (2 : ℕ)) = -Real.sqrt (1 - s ^ (2 : ℕ)) := by
  first
  | exact _root_.scalarSqrtObjective_eq_optimizer
  | exact _root_.scalarSqrtObjective_eq_optimizer (s := s) (hs0 := hs0) (hs1 := hs1)
  | solve | apply _root_.scalarSqrtObjective_eq_optimizer <;> assumption

#print axioms recovered_4

lemma recovered_5
    (y : Module.Dual ℝ E) {u : E} (hu_norm : ‖u‖ = 1)
    (hu_dual : y u = dualNorm y) (t : ℝ) (ht : 0 ≤ t) :
    ((y (t • u) : EReal) - sqrt_alpha_sq_add_norm_sq_function 1 (t • u)) =
      (((t * dualNorm y - Real.sqrt (1 + t ^ (2 : ℕ)) : ℝ)) : EReal) := by
  first
  | exact _root_.sqrtOneAddNormSqFunction_integrand_smul_unit
  | exact _root_.sqrtOneAddNormSqFunction_integrand_smul_unit (y := y) (u := u) (hu_norm := hu_norm) (hu_dual := hu_dual) (t := t) (ht := ht)
  | solve | apply _root_.sqrtOneAddNormSqFunction_integrand_smul_unit <;> assumption

#print axioms recovered_5

lemma recovered_6 (n : ℕ) :
    (n : ℝ) - Real.sqrt (1 + (n : ℝ) ^ (2 : ℕ)) =
      -(1 / ((n : ℝ) + Real.sqrt (1 + (n : ℝ) ^ (2 : ℕ)))) := by
  first
  | exact _root_.rayDifference_eq_negInv
  | exact _root_.rayDifference_eq_negInv (n := n)
  | solve | apply _root_.rayDifference_eq_negInv <;> assumption

#print axioms recovered_6

lemma recovered_7
    (y : Module.Dual ℝ E) (hy : dualNorm y ≤ 1) :
    conjugate_function (sqrt_alpha_sq_add_norm_sq_function (E := E) 1) y =
      ((-Real.sqrt (1 - dualNorm y ^ (2 : ℕ)) : ℝ) : EReal) := by
  first
  | exact _root_.sqrtOneAddNormSqFunction_conjugate_eq_of_dualNorm_le_one
  | exact _root_.sqrtOneAddNormSqFunction_conjugate_eq_of_dualNorm_le_one (y := y) (hy := hy)
  | solve | apply _root_.sqrtOneAddNormSqFunction_conjugate_eq_of_dualNorm_le_one <;> assumption

#print axioms recovered_7

lemma recovered_8
    (y : Module.Dual ℝ E) (hy : 1 < dualNorm y) :
    conjugate_function (sqrt_alpha_sq_add_norm_sq_function (E := E) 1) y = ⊤ := by
  first
  | exact _root_.sqrtOneAddNormSqFunction_conjugate_eq_top_of_one_lt_dualNorm
  | exact _root_.sqrtOneAddNormSqFunction_conjugate_eq_top_of_one_lt_dualNorm (y := y) (hy := hy)
  | solve | apply _root_.sqrtOneAddNormSqFunction_conjugate_eq_top_of_one_lt_dualNorm <;> assumption

#print axioms recovered_8

lemma recovered_9
    (y : Module.Dual ℝ E) :
    conjugate_function (sqrt_alpha_sq_add_norm_sq_function (E := E) 1) y =
      if dualNorm y ≤ 1 then
        ((-Real.sqrt (1 - dualNorm y ^ (2 : ℕ)) : ℝ) : EReal)
      else ⊤ := by
  first
  | exact _root_.sqrtOneAddNormSqFunction_conjugate_eq
  | exact _root_.sqrtOneAddNormSqFunction_conjugate_eq (y := y)
  | solve | apply _root_.sqrtOneAddNormSqFunction_conjugate_eq <;> assumption

#print axioms recovered_9

theorem recovered_10
    (α : ℝ) (hα : 0 < α) (y : Module.Dual ℝ E) :
    conjugate_function (sqrt_alpha_sq_add_norm_sq_function α) y =
      if dualNorm y ≤ 1 then
        ((-α * Real.sqrt (1 - dualNorm y ^ (2 : ℕ)) : ℝ) : EReal)
      else ⊤ := by
  first
  | exact _root_.sqrt_alpha_sq_add_norm_sq_function_conjugate_eq
  | exact _root_.sqrt_alpha_sq_add_norm_sq_function_conjugate_eq (α := α) (hα := hα) (y := y)
  | solve | apply _root_.sqrt_alpha_sq_add_norm_sq_function_conjugate_eq <;> assumption

#print axioms recovered_10
end


end


end Recovery_F_9be2b4e8d90a08b986bd22d5
