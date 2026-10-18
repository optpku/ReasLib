import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap04.Proposition_4_20
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_163e120f4fbfafdff792b17a




-- Declarations for this item will be appended below by the statement pipeline.

noncomputable section

universe u

section

variable {E : Type u} [NormedAddCommGroup E]

/- Proposition 4.20 is `source-facing`: its new mathematical content is the radius-`α` variant of
the closed-ball square-root barrier from Proposition 4.19. The ambient `core/canonical` owners are
already upstream in the project, namely `conjugate_function` and `dualNorm`, while Proposition
4.19 owns the unit-ball model function. This file therefore keeps the radius-`α` owner together
with a thin scaling bridge to the unit-ball owner, rather than introducing parallel local copies of
the chapter's canonical convex-analysis API. -/

/-  The extended-real-valued function equal to `-√(α² - ‖x‖²)` on the closed ball of radius `α`
and `∞` outside that ball. -/

def recovered_0 (α : ℝ) : E → EReal :=
  fun x ↦
    if ‖x‖ ≤ α then ((-Real.sqrt (α ^ (2 : ℕ) - ‖x‖ ^ (2 : ℕ)) : ℝ) : EReal) else ⊤

-- Proof sketch: unfold `negative_sqrt_alpha_sq_sub_norm_sq_extension`; the statement is exactly
-- its defining conditional formula.
/-  Evaluating `negative_sqrt_alpha_sq_sub_norm_sq_extension α` returns `-√(α² - ‖x‖²)` on the
closed ball of radius `α` and `∞` outside. -/

example : @recovered_0 = @_root_.negative_sqrt_alpha_sq_sub_norm_sq_extension := rfl
#print axioms recovered_0

theorem recovered_1 (α : ℝ) (x : E) :
    negative_sqrt_alpha_sq_sub_norm_sq_extension α x =
      if ‖x‖ ≤ α then ((-Real.sqrt (α ^ (2 : ℕ) - ‖x‖ ^ (2 : ℕ)) : ℝ) : EReal) else ⊤ := by
  first
  | exact _root_.negative_sqrt_alpha_sq_sub_norm_sq_extension_apply
  | exact _root_.negative_sqrt_alpha_sq_sub_norm_sq_extension_apply (α := α) (x := x)
  | solve | apply _root_.negative_sqrt_alpha_sq_sub_norm_sq_extension_apply <;> assumption

#print axioms recovered_1

@[simp] theorem recovered_2
    (α : ℝ) {x : E} (hx : ‖x‖ ≤ α) :
    negative_sqrt_alpha_sq_sub_norm_sq_extension α x =
      ((-Real.sqrt (α ^ (2 : ℕ) - ‖x‖ ^ (2 : ℕ)) : ℝ) : EReal) := by
  first
  | exact _root_.negative_sqrt_alpha_sq_sub_norm_sq_extension_of_norm_le
  | exact _root_.negative_sqrt_alpha_sq_sub_norm_sq_extension_of_norm_le (α := α) (x := x) (hx := hx)
  | solve | apply _root_.negative_sqrt_alpha_sq_sub_norm_sq_extension_of_norm_le <;> assumption

#print axioms recovered_2

@[simp] theorem recovered_3
    (α : ℝ) {x : E} (hx : α < ‖x‖) :
    negative_sqrt_alpha_sq_sub_norm_sq_extension α x = ⊤ := by
  first
  | exact _root_.negative_sqrt_alpha_sq_sub_norm_sq_extension_of_lt_norm
  | exact _root_.negative_sqrt_alpha_sq_sub_norm_sq_extension_of_lt_norm (α := α) (x := x) (hx := hx)
  | solve | apply _root_.negative_sqrt_alpha_sq_sub_norm_sq_extension_of_lt_norm <;> assumption

#print axioms recovered_3
end

section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

recall conjugate_function
recall dualNorm

omit [FiniteDimensional ℝ E] in
/-  Helper for Proposition 4.20: scaling by `1 / α` identifies the closed ball of radius `α`
with the closed unit ball when `α > 0`. -/

lemma recovered_4 (α : ℝ) (hα : 0 < α) (x : E) :
    ‖(1 / α) • x‖ ≤ 1 ↔ ‖x‖ ≤ α := by
  first
  | exact _root_.norm_inv_smul_le_one_iff
  | exact _root_.norm_inv_smul_le_one_iff (α := α) (hα := hα) (x := x)
  | solve | apply _root_.norm_inv_smul_le_one_iff <;> assumption

#print axioms recovered_4
omit [FiniteDimensional ℝ E] in
/-  Helper for Proposition 4.20: on the closed ball of radius `α`, the radical
`√(α² - ‖x‖²)` rescales to the unit-ball radical from Proposition 4.19. -/

lemma recovered_5
    (α : ℝ) (hα : 0 < α) {x : E} (hx : ‖x‖ ≤ α) :
    Real.sqrt (α ^ (2 : ℕ) - ‖x‖ ^ (2 : ℕ)) =
      α * Real.sqrt (1 - ‖(1 / α) • x‖ ^ (2 : ℕ)) := by
  first
  | exact _root_.sqrt_alpha_sq_sub_norm_sq_rescale
  | exact _root_.sqrt_alpha_sq_sub_norm_sq_rescale (α := α) (hα := hα) (x := x) (hx := hx)
  | solve | apply _root_.sqrt_alpha_sq_sub_norm_sq_rescale <;> assumption

#print axioms recovered_5
omit [FiniteDimensional ℝ E] in
-- Proof sketch: for `α > 0`, the bound `‖x‖ ≤ α` is equivalent to
-- `‖(1 / α) • x‖ ≤ 1`, and the radical rescales as
-- `α * √(1 - ‖(1 / α) • x‖²) = √(α² - ‖x‖²)`. Thus evaluating the radius-`α` barrier at `x`
-- agrees with the positive scalar multiple/precomposition of the unit-ball owner from
-- Proposition 4.19.
/-  For `α > 0`, evaluating the radius-`α` square-root barrier at `x` agrees with the positive
scalar multiple and inverse scaling precomposition of Proposition 4.19's unit-ball barrier. -/

theorem recovered_6
    (α : ℝ) (hα : 0 < α) (x : E) :
    negative_sqrt_alpha_sq_sub_norm_sq_extension α x =
      (α : EReal) * negative_sqrt_one_sub_norm_sq_extension ((1 / α) • x) := by
  first
  | exact _root_.negative_sqrt_alpha_sq_sub_norm_sq_extension_eq_pos_real_mul_unit_ball
  | exact _root_.negative_sqrt_alpha_sq_sub_norm_sq_extension_eq_pos_real_mul_unit_ball (α := α) (hα := hα) (x := x)
  | solve | apply _root_.negative_sqrt_alpha_sq_sub_norm_sq_extension_eq_pos_real_mul_unit_ball <;> assumption

#print axioms recovered_6

theorem recovered_7
    (α : ℝ) (hα : 0 < α) (y : Module.Dual ℝ E) :
    conjugate_function (negative_sqrt_alpha_sq_sub_norm_sq_extension α) y =
      ((α * Real.sqrt (1 + dualNorm y ^ (2 : ℕ)) : ℝ) : EReal) := by
  first
  | exact _root_.negative_sqrt_alpha_sq_sub_norm_sq_extension_conjugate_eq
  | exact _root_.negative_sqrt_alpha_sq_sub_norm_sq_extension_conjugate_eq (α := α) (hα := hα) (y := y)
  | solve | apply _root_.negative_sqrt_alpha_sq_sub_norm_sq_extension_conjugate_eq <;> assumption

#print axioms recovered_7
end


end


end Recovery_F_163e120f4fbfafdff792b17a
