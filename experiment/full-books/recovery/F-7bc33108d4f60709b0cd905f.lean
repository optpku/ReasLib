import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap09.Lemma_9_15
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_7bc33108d4f60709b0cd905f








-- Declarations for this item will be appended below by the statement pipeline.

open scoped BigOperators

noncomputable section

section

variable {ι : Type*} [Fintype ι]

/-
Domain sampling for Lemma 9.15 uses the existing optimization owner `IsMinOn` from mathlib and
the nearby project pattern of a concrete objective together with atomic minimizer/value lemmas, as
in `finite_intersection_orthogonal_projection_isMinOn` with its direct quadratic objective surface
and the canonical Chapter 8 argmin owner applied to
`polytope_quadratic_vertex_linear_objective`.

This item is `source-facing`: it introduces the fixed-iteration ratio objective and the constant
step family singled out by the textbook. The primitive data are the coefficients `α`, `β`, the
finite index family of steps, and the step family itself. The `core/canonical` owner for the
finite aggregation is therefore an arbitrary `Fintype`-indexed family `ι → ℝ`; the textbook
`m`-step presentation is the specialization `ι = Fin m`, not a second owner. Positivity of the
uniform family and its minimizing property are derived API, so they are stated as separate
theorems rather than bundled into one conjunction. -/

/-  The objective function in the fixed-iteration step-size optimization problem. -/

def recovered_0 (α β : ℝ) (t : ι → ℝ) : ℝ :=
  (α + β * ∑ k, (t k) ^ 2) / ∑ k, t k

/-  The constant step family `t_i = √(α / (β |ι|))` from Lemma 9.15. -/

example : @recovered_0 = @_root_.fixed_iteration_objective := rfl
#print axioms recovered_0

def recovered_1 (ι : Type*) [Fintype ι] (α β : ℝ) : ι → ℝ :=
  fun _ ↦ Real.sqrt (α / (β * Fintype.card ι))

-- Proof sketch: `fixed_iteration_uniform_steps` is definitionally a constant function.
/-  The uniform family from Lemma 9.15 is the constant function with value
`√(α / (β |ι|))`. -/

example : @recovered_1 = @_root_.fixed_iteration_uniform_steps := rfl
#print axioms recovered_1

theorem recovered_2 (α β : ℝ) :
    fixed_iteration_uniform_steps ι α β = fun _ ↦ Real.sqrt (α / (β * Fintype.card ι)) := by
  first
  | exact _root_.fixed_iteration_uniform_steps_eq_const
  | solve | apply _root_.fixed_iteration_uniform_steps_eq_const <;> assumption

#print axioms recovered_2

@[simp] theorem recovered_3
    (α β : ℝ) (i : ι) :
    fixed_iteration_uniform_steps ι α β i = Real.sqrt (α / (β * Fintype.card ι)) := by
  first
  | exact _root_.fixed_iteration_uniform_steps_apply
  | solve | apply _root_.fixed_iteration_uniform_steps_apply <;> assumption

#print axioms recovered_3

theorem recovered_4
    [Nonempty ι] {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    ∀ i : ι, 0 < fixed_iteration_uniform_steps ι α β i := by
  first
  | exact _root_.fixed_iteration_uniform_steps_pos
  | solve | apply _root_.fixed_iteration_uniform_steps_pos <;> assumption

#print axioms recovered_4

lemma recovered_5
    [Nonempty ι] {t : ι → ℝ} (ht : ∀ i, 0 < t i) :
    0 < ∑ i, t i := by
  first
  | exact _root_.sum_pos_of_pos
  | solve | apply _root_.sum_pos_of_pos <;> assumption

#print axioms recovered_5

lemma recovered_6
    [Nonempty ι] {α β : ℝ} (hβ : 0 < β) {t : ι → ℝ} (ht : ∀ i, 0 < t i) :
    let S := ∑ i, t i
    let n : ℝ := Fintype.card ι
    fixed_iteration_objective α β t ≥ α / S + (β / n) * S := by
  first
  | exact _root_.fixedIterationObjectiveGeReducedObjective
  | solve | apply _root_.fixedIterationObjectiveGeReducedObjective <;> assumption

#print axioms recovered_6

lemma recovered_7
    [Nonempty ι] {α β s : ℝ} (hα : 0 < α) (hβ : 0 < β) (hs : 0 < s) :
    let n : ℝ := Fintype.card ι
    α / s + (β / n) * s ≥ 2 * Real.sqrt (α * β / n) := by
  first
  | exact _root_.fixedIterationReducedObjectiveGeOptimalValue
  | solve | apply _root_.fixedIterationReducedObjectiveGeOptimalValue <;> assumption

#print axioms recovered_7

lemma recovered_8
    [Nonempty ι] {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    fixed_iteration_objective α β (fixed_iteration_uniform_steps ι α β) =
      2 * Real.sqrt (α * β / Fintype.card ι) := by
  first
  | exact _root_.fixedIterationUniformObjectiveEqOptimalValue
  | solve | apply _root_.fixedIterationUniformObjectiveEqOptimalValue <;> assumption

#print axioms recovered_8

theorem recovered_9
    [Nonempty ι] {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    IsMinOn (fixed_iteration_objective α β)
      {t : ι → ℝ | ∀ i, 0 < t i}
      (fixed_iteration_uniform_steps ι α β) := by
  first
  | exact _root_.fixed_iteration_objective_minimized_by_uniform_steps
  | solve | apply _root_.fixed_iteration_objective_minimized_by_uniform_steps <;> assumption

#print axioms recovered_9

theorem recovered_10
    [Nonempty ι] {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    fixed_iteration_objective α β (fixed_iteration_uniform_steps ι α β) =
      2 * Real.sqrt (α * β / Fintype.card ι) := by
  first
  | exact _root_.fixed_iteration_objective_uniform_step_value
  | solve | apply _root_.fixed_iteration_objective_uniform_step_value <;> assumption

#print axioms recovered_10
end


end


end Recovery_F_7bc33108d4f60709b0cd905f
