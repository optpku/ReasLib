import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap06.Definition_6_8
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_347eff1d2a4baed525dd469d




-- Declarations for this item will be appended below by the statement pipeline.

universe u

noncomputable section

section

variable {E : Type u} [NormedAddCommGroup E]

/- Definition 6.8 is `source-facing`: the new owner here is the Huber loss itself. The chapter's
canonical smoothing-parameter owner is `PosReal` from Definition 6.7, so the Huber owner should
use that positive parameter directly rather than a bare real together with a separate positivity
proof. Although the text states the Euclidean formula, the defining expression only depends on
the norm, so the ambient abstraction level stays at the chapter's canonical normed-additive-space
layer rather than a coordinate model such as `ℝ^n`. -/

/-  Definition 6.8: for a positive smoothing parameter `μ`, the Huber function is the radial
piecewise function that equals `(1 / (2 * μ)) ‖x‖²` on the closed ball `‖x‖ ≤ μ` and
`‖x‖ - μ / 2` outside that ball. -/

def recovered_0 (μ : PosReal) : E → ℝ :=
  fun x ↦ if ‖x‖ ≤ μ then (1 / (2 * μ)) * ‖x‖ ^ (2 : ℕ) else ‖x‖ - μ / 2


-- Proof sketch: unfold `huber_function`; the displayed piecewise formula is exactly the defining
-- expression.
/-  Evaluating the Huber function at `x` gives its defining piecewise radial formula. -/

example : @recovered_0 = @_root_.huber_function := rfl
#print axioms recovered_0

@[simp] theorem recovered_1 (μ : PosReal) (x : E) :
    H[μ] x =
      if ‖x‖ ≤ μ then (1 / (2 * μ)) * ‖x‖ ^ (2 : ℕ) else ‖x‖ - μ / 2 := by
  first
  | exact _root_.huber_function_apply
  | exact _root_.huber_function_apply (μ := μ) (x := x)
  | solve | apply _root_.huber_function_apply <;> assumption

#print axioms recovered_1

@[simp] theorem recovered_2 (μ : PosReal) :
    (H[μ] : E → ℝ) =
      fun x ↦ if ‖x‖ ≤ μ then (1 / (2 * μ)) * ‖x‖ ^ (2 : ℕ) else ‖x‖ - μ / 2 := by
  first
  | exact _root_.huber_function_def
  | exact _root_.huber_function_def (μ := μ)
  | solve | apply _root_.huber_function_def <;> assumption

#print axioms recovered_2

theorem recovered_3 (μ : PosReal) {x : E} (hx : ‖x‖ ≤ μ) :
    H[μ] x = (1 / (2 * μ)) * ‖x‖ ^ (2 : ℕ) := by
  first
  | exact _root_.huber_function_of_norm_le
  | exact _root_.huber_function_of_norm_le (μ := μ) (x := x) (hx := hx)
  | solve | apply _root_.huber_function_of_norm_le <;> assumption

#print axioms recovered_3

theorem recovered_4 (μ : PosReal) {x : E} (hx : μ < ‖x‖) :
    H[μ] x = ‖x‖ - μ / 2 := by
  first
  | exact _root_.huber_function_of_mu_lt_norm
  | exact _root_.huber_function_of_mu_lt_norm (μ := μ) (x := x) (hx := hx)
  | solve | apply _root_.huber_function_of_mu_lt_norm <;> assumption

#print axioms recovered_4
end


end


end Recovery_F_347eff1d2a4baed525dd469d
