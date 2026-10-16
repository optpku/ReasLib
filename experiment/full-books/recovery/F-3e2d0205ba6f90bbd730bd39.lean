import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Example2_2
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_3e2d0205ba6f90bbd730bd39




-- Declarations for this item will be appended below by the statement pipeline.

noncomputable section

/-  The extended-real-valued example that equals `1 / x` on the positive ray and `∞` elsewhere. -/

def recovered_0 : ℝ → EReal :=
  fun x ↦ if 0 < x then ((1 / x : ℝ) : EReal) else ⊤

-- Proof sketch: this is the defining equation of `positive_reciprocal_barrier`.
/-  Evaluating `positive_reciprocal_barrier` at `x` gives the textbook piecewise formula. -/

example : @recovered_0 = @_root_.positive_reciprocal_barrier := rfl
#print axioms recovered_0

@[simp] theorem recovered_1 (x : ℝ) :
    positive_reciprocal_barrier x = if 0 < x then ((1 / x : ℝ) : EReal) else ⊤ := by
  first
  | exact _root_.positive_reciprocal_barrier_apply
  | exact _root_.positive_reciprocal_barrier_apply (x := x)
  | solve | apply _root_.positive_reciprocal_barrier_apply <;> assumption

#print axioms recovered_1

theorem recovered_2 {x : ℝ} (hx : 0 < x) :
    positive_reciprocal_barrier x = ((1 / x : ℝ) : EReal) := by
  first
  | exact _root_.positive_reciprocal_barrier_of_pos
  | exact _root_.positive_reciprocal_barrier_of_pos (x := x) (hx := hx)
  | solve | apply _root_.positive_reciprocal_barrier_of_pos <;> assumption

#print axioms recovered_2

theorem recovered_3 {x : ℝ} (hx : x ≤ 0) :
    positive_reciprocal_barrier x = ⊤ := by
  first
  | exact _root_.positive_reciprocal_barrier_of_nonpos
  | exact _root_.positive_reciprocal_barrier_of_nonpos (x := x) (hx := hx)
  | solve | apply _root_.positive_reciprocal_barrier_of_nonpos <;> assumption

#print axioms recovered_3

theorem recovered_4 :
    effective_domain positive_reciprocal_barrier = Set.Ioi (0 : ℝ) := by
  first
  | exact _root_.positive_reciprocal_barrier_effective_domain_eq
  | solve | apply _root_.positive_reciprocal_barrier_effective_domain_eq <;> assumption

#print axioms recovered_4

@[simp] theorem recovered_5 (x : ℝ) :
    x ∈ effective_domain positive_reciprocal_barrier ↔ 0 < x := by
  first
  | exact _root_.mem_effective_domain_positive_reciprocal_barrier
  | exact _root_.mem_effective_domain_positive_reciprocal_barrier (x := x)
  | solve | apply _root_.mem_effective_domain_positive_reciprocal_barrier <;> assumption

#print axioms recovered_5

theorem recovered_6 :
    ¬ IsClosed (effective_domain positive_reciprocal_barrier) := by
  first
  | exact _root_.positive_reciprocal_barrier_effective_domain_not_closed
  | solve | apply _root_.positive_reciprocal_barrier_effective_domain_not_closed <;> assumption

#print axioms recovered_6

theorem recovered_7 :
    realEpigraph positive_reciprocal_barrier =
      {p : ℝ × ℝ | 0 < p.1 ∧ (1 : ℝ) ≤ p.1 * p.2} := by
  first
  | exact _root_.positive_reciprocal_barrier_real_epigraph_eq
  | solve | apply _root_.positive_reciprocal_barrier_real_epigraph_eq <;> assumption

#print axioms recovered_7

@[simp] theorem recovered_8 (x y : ℝ) :
    (x, y) ∈ realEpigraph positive_reciprocal_barrier ↔ 0 < x ∧ (1 : ℝ) ≤ x * y := by
  first
  | exact _root_.mem_realEpigraph_positive_reciprocal_barrier_iff
  | exact _root_.mem_realEpigraph_positive_reciprocal_barrier_iff (x := x) (y := y)
  | solve | apply _root_.mem_realEpigraph_positive_reciprocal_barrier_iff <;> assumption

#print axioms recovered_8

theorem recovered_9 :
    IsClosed (realEpigraph positive_reciprocal_barrier) := by
  first
  | exact _root_.positive_reciprocal_barrier_real_epigraph_is_closed
  | solve | apply _root_.positive_reciprocal_barrier_real_epigraph_is_closed <;> assumption

#print axioms recovered_9

theorem recovered_10 :
    IsClosed {p : ℝ × EReal | positive_reciprocal_barrier p.1 ≤ p.2} := by
  first
  | exact _root_.positive_reciprocal_barrier_epigraph_is_closed
  | solve | apply _root_.positive_reciprocal_barrier_epigraph_is_closed <;> assumption

#print axioms recovered_10

theorem recovered_11 :
    LowerSemicontinuous positive_reciprocal_barrier := by
  first
  | exact _root_.positive_reciprocal_barrier_lowerSemicontinuous
  | solve | apply _root_.positive_reciprocal_barrier_lowerSemicontinuous <;> assumption

#print axioms recovered_11
end



end Recovery_F_3e2d0205ba6f90bbd730bd39
