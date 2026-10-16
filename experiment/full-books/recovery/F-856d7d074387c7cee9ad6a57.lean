import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap09.MirrorDescentStepsize
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_856d7d074387c7cee9ad6a57




noncomputable section

universe u

/- Chapter 9 reuses two explicit mirror-descent stepsize sequences across the asymptotic-rate
items. They are not a second owner for mirror descent itself; they are source-facing named step
rules attached to the existing trajectory predicates. Keeping them in a small support owner avoids
importing a theorem file merely to reuse the canonical sequence. -/

section

/-  The predefined diminishing mirror-descent stepsize family
`t_k = √(2σ) / (L_f √(k + 1))`. -/

def recovered_0 (Lf σ : ℝ) : ℕ → ℝ :=
  fun k ↦ Real.sqrt (2 * σ) / (Lf * Real.sqrt ((k : ℝ) + 1))

/-  Evaluating the predefined diminishing stepsize family at iteration `k` gives the textbook
closed form `√(2σ) / (L_f √(k + 1))`. -/

example : @recovered_0 = @_root_.mirror_descent_predefined_diminishing_stepsize := rfl
#print axioms recovered_0

@[simp] theorem recovered_1 (Lf σ : ℝ) (k : ℕ) :
    mirror_descent_predefined_diminishing_stepsize Lf σ k =
      Real.sqrt (2 * σ) / (Lf * Real.sqrt ((k : ℝ) + 1)) := by
  first
  | exact _root_.mirror_descent_predefined_diminishing_stepsize_apply
  | solve | apply _root_.mirror_descent_predefined_diminishing_stepsize_apply <;> assumption

#print axioms recovered_1
end

section

variable {E : Type u} [NormedAddCommGroup E]

/-  The adaptive mirror-descent stepsize family from Theorem 9.18: it uses the fallback bound
`L_f` when the chosen subgradient vanishes and otherwise uses the realized norm `‖g_k‖`. -/

def recovered_2 (Lf σ : ℝ) (g : ℕ → E) : ℕ → ℝ :=
  fun k ↦
    if _ : ‖g k‖ = 0 then
      Real.sqrt (2 * σ) / (Lf * Real.sqrt ((k : ℝ) + 1))
    else
      Real.sqrt (2 * σ) / (‖g k‖ * Real.sqrt ((k : ℝ) + 1))

/- If the chosen subgradient vanishes at iteration `k`, the adaptive stepsize rule agrees with the
fallback formula `√(2σ) / (L_f √(k + 1))`. -/

example : @recovered_2 = @_root_.mirror_descent_adaptive_stepsize := rfl
#print axioms recovered_2

@[simp] theorem recovered_3
    (Lf σ : ℝ) (g : ℕ → E) {k : ℕ} (hg : g k = 0) :
    mirror_descent_adaptive_stepsize Lf σ g k =
      Real.sqrt (2 * σ) / (Lf * Real.sqrt ((k : ℝ) + 1)) := by
  first
  | exact _root_.mirror_descent_adaptive_stepsize_apply_zero
  | solve | apply _root_.mirror_descent_adaptive_stepsize_apply_zero <;> assumption

#print axioms recovered_3

@[simp] theorem recovered_4
    (Lf σ : ℝ) (g : ℕ → E) {k : ℕ} (hg : g k ≠ 0) :
    mirror_descent_adaptive_stepsize Lf σ g k =
      Real.sqrt (2 * σ) / (‖g k‖ * Real.sqrt ((k : ℝ) + 1)) := by
  first
  | exact _root_.mirror_descent_adaptive_stepsize_apply_nonzero
  | solve | apply _root_.mirror_descent_adaptive_stepsize_apply_nonzero <;> assumption

#print axioms recovered_4
end


end


end Recovery_F_856d7d074387c7cee9ad6a57
