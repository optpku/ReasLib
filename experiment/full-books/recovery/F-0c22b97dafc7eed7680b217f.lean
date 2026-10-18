import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_14
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_0c22b97dafc7eed7680b217f





-- Declarations for this item will be appended below by the statement pipeline.

noncomputable section

/- Example 6.14 is `source-facing`: the primitive data are the scalar slope `μ` and the interval
bound `α`. Domain sampling in the chapter shows that the owner abstractions for the same notion are
already upstream:

- Chapter 2's `extendedIndicator` for interval constraints,
- Lemma 6.5's interval-indicator proximal formula,
- Theorem 6.13's affine/quadratic proximal transport.

Accordingly, the file keeps only the source penalty, and derives the closed-form proximal
singleton directly from the owner-level interval-indicator API rather than duplicating a local
bridge definition. -/

/-  The truncated linear penalty `x ↦ μ x` on `[0, α] ∩ ℝ` and `∞` outside that interval. -/

def recovered_0 (μ : ℝ) (α : ENNReal) : ℝ → EReal :=
  extendedIndicator {y : ℝ | 0 ≤ y ∧ (y : EReal) ≤ (α : EReal)} +
    fun x ↦ ((μ * x : ℝ) : EReal)

/-  Evaluating the truncated linear penalty gives the affine term plus the indicator of the
feasible interval `[0, α] ∩ ℝ`. -/

example : @recovered_0 = @_root_.truncated_linear_penalty := rfl
#print axioms recovered_0

@[simp] theorem recovered_1 (μ x : ℝ) (α : ENNReal) :
    truncated_linear_penalty μ α x =
      extendedIndicator {y : ℝ | 0 ≤ y ∧ (y : EReal) ≤ (α : EReal)} x + ((μ * x : ℝ) : EReal) := by
  first
  | exact _root_.truncated_linear_penalty_apply
  | exact _root_.truncated_linear_penalty_apply (μ := μ) (x := x) (α := α)
  | solve | apply _root_.truncated_linear_penalty_apply <;> assumption

#print axioms recovered_1

theorem recovered_2
    (μ : ℝ) (α : ENNReal) (x : ℝ) :
    prox[truncated_linear_penalty μ α] x =
      {if α = ⊤ then max (x - μ) 0 else min (max (x - μ) 0) α.toReal} := by
  first
  | exact _root_.prox_truncated_linear_penalty_eq_singleton
  | exact _root_.prox_truncated_linear_penalty_eq_singleton (μ := μ) (α := α) (x := x)
  | solve | apply _root_.prox_truncated_linear_penalty_eq_singleton <;> assumption

#print axioms recovered_2
end



end Recovery_F_0c22b97dafc7eed7680b217f
