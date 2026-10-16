import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap09.Text_9_7
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_f7026cde5a0bc5b6bbce7708



-- Declarations for this item will be appended below by the statement pipeline.

noncomputable section

/- Text 9.7 is `bridge/view`: the chapter owner for the constant minimizing step family is already
`fixed_iteration_uniform_steps` from Lemma 9.15. This file keeps the mirror-descent specialization
and the textbook closed forms, but does not introduce a second owner for the same family. -/

/-  The textbook constant step family from Text 9.7, indexed by the first `N + 1` iterations. -/

def recovered_0 (Theta0 Lf σ : ℝ) (N : ℕ) : Fin (N + 1) → ℝ :=
  fun _ ↦ Real.sqrt (2 * Theta0 * σ) / (Lf * Real.sqrt (N + 1 : ℝ))

/-  Evaluating the textbook step family at any iteration index returns the same constant value. -/

example : @recovered_0 = @_root_.mirror_descent_textbook_stepsize := rfl
#print axioms recovered_0

@[simp] theorem recovered_1
    (Theta0 Lf σ : ℝ) (N : ℕ) (i : Fin (N + 1)) :
    mirror_descent_textbook_stepsize Theta0 Lf σ N i =
      Real.sqrt (2 * Theta0 * σ) / (Lf * Real.sqrt (N + 1 : ℝ)) := by
  first
  | exact _root_.mirror_descent_textbook_stepsize_apply
  | exact _root_.mirror_descent_textbook_stepsize_apply (Theta0 := Theta0) (Lf := Lf) (σ := σ) (N := N) (i := i)
  | solve | apply _root_.mirror_descent_textbook_stepsize_apply <;> assumption

#print axioms recovered_1

theorem recovered_2
    (Theta0 Lf σ : ℝ) (N : ℕ)
    (hLf : 0 < Lf) (hσ : 0 < σ) :
    fixed_iteration_uniform_steps (Fin (N + 1)) Theta0 (Lf ^ 2 / (2 * σ)) =
      mirror_descent_textbook_stepsize Theta0 Lf σ N := by
  first
  | exact _root_.fixed_iteration_uniform_steps_eq_mirror_descent_textbook_stepsize
  | exact _root_.fixed_iteration_uniform_steps_eq_mirror_descent_textbook_stepsize (Theta0 := Theta0) (Lf := Lf) (σ := σ) (N := N) (hLf := hLf) (hσ := hσ)
  | solve | apply _root_.fixed_iteration_uniform_steps_eq_mirror_descent_textbook_stepsize <;> assumption

#print axioms recovered_2

theorem recovered_3
    (Theta0 Lf σ : ℝ) (N : ℕ) (hTheta0 : 0 < Theta0) (hLf : 0 < Lf) (hσ : 0 < σ) :
    ∀ i : Fin (N + 1),
      0 < mirror_descent_textbook_stepsize Theta0 Lf σ N i := by
  first
  | exact _root_.mirror_descent_optimal_constant_stepsize_pos
  | exact _root_.mirror_descent_optimal_constant_stepsize_pos (Theta0 := Theta0) (Lf := Lf) (σ := σ) (N := N) (hTheta0 := hTheta0) (hLf := hLf) (hσ := hσ)
  | solve | apply _root_.mirror_descent_optimal_constant_stepsize_pos <;> assumption

#print axioms recovered_3

lemma recovered_4
    (Theta0 Lf σ : ℝ) (N : ℕ) (hTheta0 : 0 < Theta0) (hLf : 0 < Lf) (hσ : 0 < σ) :
    2 * Real.sqrt (Theta0 * (Lf ^ 2 / (2 * σ)) / (N + 1 : ℝ)) =
      Lf * Real.sqrt (2 * Theta0) / Real.sqrt (σ * (N + 1 : ℝ)) := by
  first
  | exact _root_.mirrorDescentUniformObjectiveValueEqTextbookBound
  | exact _root_.mirrorDescentUniformObjectiveValueEqTextbookBound (Theta0 := Theta0) (Lf := Lf) (σ := σ) (N := N) (hTheta0 := hTheta0) (hLf := hLf) (hσ := hσ)
  | solve | apply _root_.mirrorDescentUniformObjectiveValueEqTextbookBound <;> assumption

#print axioms recovered_4

theorem recovered_5
    (Theta0 Lf σ : ℝ) (N : ℕ) (hTheta0 : 0 < Theta0) (hLf : 0 < Lf) (hσ : 0 < σ) :
    IsMinOn (fixed_iteration_objective Theta0 (Lf ^ 2 / (2 * σ)))
        {t : Fin (N + 1) → ℝ | ∀ i, 0 < t i}
        (mirror_descent_textbook_stepsize Theta0 Lf σ N) ∧
      fixed_iteration_objective Theta0 (Lf ^ 2 / (2 * σ))
          (mirror_descent_textbook_stepsize Theta0 Lf σ N) =
        Lf * Real.sqrt (2 * Theta0) / Real.sqrt (σ * (N + 1 : ℝ)) := by
  first
  | exact _root_.mirror_descent_optimal_constant_stepsize_minimizes_fixed_iteration_bound
  | exact _root_.mirror_descent_optimal_constant_stepsize_minimizes_fixed_iteration_bound (Theta0 := Theta0) (Lf := Lf) (σ := σ) (N := N) (hTheta0 := hTheta0) (hLf := hLf) (hσ := hσ)
  | solve | apply _root_.mirror_descent_optimal_constant_stepsize_minimizes_fixed_iteration_bound <;> assumption

#print axioms recovered_5
end



end Recovery_F_f7026cde5a0bc5b6bbce7708
