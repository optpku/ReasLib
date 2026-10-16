import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap10.Lemma_10_61
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_0e7f4d5dba575ba189a18675




-- Declarations for this item will be appended below by the statement pipeline.

noncomputable section

universe u

open Metric

section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-  The set `Λ_a` of primal counterparts of a dual vector `a`: the unit-ball points where the
pairing with `a` attains the operator norm. This is equivalent to the source's zero/nonzero
case split, but keeps only the canonical primitive data on the continuous dual. -/

def recovered_0 (a : E →L[ℝ] ℝ) : Set E :=
  { x : E | ‖x‖ ≤ 1 ∧ a x = ‖a‖ }


example : @recovered_0 = @_root_.primalCounterparts := rfl
#print axioms recovered_0
end

-- Chapter 7 owns the public `Λ[...]` notation. Keep this chapter-specific overload private so
-- importing both chapters does not duplicate the generated global parser declaration.
local notation "Λ[" a "]" => primalCounterparts a

section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-  Helper for Lemma 10.61: a maximizer of a real linear functional on the symmetric closed unit
ball controls the absolute value of that functional everywhere on the ball. -/

lemma recovered_1
    {a : E →L[ℝ] ℝ} {x0 x : E}
    (_hx0 : x0 ∈ closedBall (0 : E) 1)
    (hmax : IsMaxOn a (closedBall (0 : E) 1) x0)
    (hx : x ∈ closedBall (0 : E) 1) :
    ‖a x‖ ≤ a x0 := by
  first
  | exact _root_.norm_apply_le_of_isMaxOn_closedBall
  | exact _root_.norm_apply_le_of_isMaxOn_closedBall (a := a) (x0 := x0) (x := x) (_hx0 := _hx0) (hmax := hmax) (hx := hx)
  | solve | apply _root_.norm_apply_le_of_isMaxOn_closedBall <;> assumption

#print axioms recovered_1

lemma recovered_2
    {a : E →L[ℝ] ℝ} {x0 : E}
    (hx0 : x0 ∈ closedBall (0 : E) 1)
    (hmax : IsMaxOn a (closedBall (0 : E) 1) x0) :
    ‖a‖ ≤ a x0 := by
  first
  | exact _root_.norm_le_apply_of_isMaxOn_closedBall
  | exact _root_.norm_le_apply_of_isMaxOn_closedBall (a := a) (x0 := x0) (hx0 := hx0) (hmax := hmax)
  | solve | apply _root_.norm_le_apply_of_isMaxOn_closedBall <;> assumption

#print axioms recovered_2

theorem recovered_3
    {a : E →L[ℝ] ℝ} {aDagger : E} :
    aDagger ∈ Λ[a] ↔
      aDagger ∈ closedBall (0 : E) 1 ∧ IsMaxOn a (closedBall (0 : E) 1) aDagger := by
  first
  | exact _root_.mem_Λ_iff
  | exact _root_.mem_Λ_iff (a := a) (aDagger := aDagger)
  | solve | apply _root_.mem_Λ_iff <;> assumption

#print axioms recovered_3

theorem recovered_4
    {a : E →L[ℝ] ℝ} (ha : a ≠ 0) {aDagger : E}
    (haDagger : aDagger ∈ Λ[a]) :
    ‖aDagger‖ = 1 := by
  first
  | exact _root_.norm_eq_one_of_mem_primalCounterparts
  | exact _root_.norm_eq_one_of_mem_primalCounterparts (a := a) (ha := ha) (aDagger := aDagger) (haDagger := haDagger)
  | solve | apply _root_.norm_eq_one_of_mem_primalCounterparts <;> assumption

#print axioms recovered_4

theorem recovered_5
    {a : E →L[ℝ] ℝ} (ha : a = 0) :
    Λ[a] = closedBall (0 : E) 1 := by
  first
  | exact _root_.primalCounterparts_eq_closedBall_of_eq_zero
  | exact _root_.primalCounterparts_eq_closedBall_of_eq_zero (a := a) (ha := ha)
  | solve | apply _root_.primalCounterparts_eq_closedBall_of_eq_zero <;> assumption

#print axioms recovered_5

theorem recovered_6
    {a : E →L[ℝ] ℝ} {aDagger : E}
    (haDagger : aDagger ∈ Λ[a]) :
    a aDagger = ‖a‖ := by
  first
  | exact _root_.apply_eq_norm_of_mem_primalCounterparts
  | exact _root_.apply_eq_norm_of_mem_primalCounterparts (a := a) (aDagger := aDagger) (haDagger := haDagger)
  | solve | apply _root_.apply_eq_norm_of_mem_primalCounterparts <;> assumption

#print axioms recovered_6
end


end


end Recovery_F_0e7f4d5dba575ba189a18675
