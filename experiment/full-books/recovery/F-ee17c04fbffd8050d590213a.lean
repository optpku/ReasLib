import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap07.Definition_7_9
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_ee17c04fbffd8050d590213a



-- Declarations for this item will be appended below by the statement pipeline.

namespace Function

noncomputable section

section

variable {n : ℕ}

/- Definition 7.9 is `source-facing`: the textbook notion is a proper function on `ℝ^n` that is
invariant under the signed-permutation symmetries collected in `Λ^G_n`. Since the present item
also gives the canonical normal-form characterization `f x = f (|x|↓)`, the clean owner-level
API keeps that canonical representative visible as a concrete rearrangement operator and models the
property itself as a properness class on functions. -/

/-  The decreasing rearrangement of the coordinates of `x`, obtained by sorting the coordinate
list in weakly decreasing order and reading it back as a vector in `ℝ^n`. -/

def recovered_0 (x : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ (((List.ofFn x).mergeSort (· ≥ ·)).getD i 0)

scoped postfix:max "↓" => Function.descendingRearrangement


example : @Function.recovered_0 = @_root_.Function.descendingRearrangement := rfl
#print axioms Function.recovered_0
abbrev descendingRearrangement := @Function.recovered_0
open scoped Function

-- Proof sketch: unfold `descendingRearrangement`; evaluation at coordinate `i` is definitionally
-- the `i`-th entry of the decreasingly sorted coordinate list.
/-  Evaluating `descendingRearrangement x` returns the corresponding entry of the decreasingly
sorted coordinate list of `x`. -/

theorem recovered_1 (x : Fin n → ℝ) (i : Fin n) :
    descendingRearrangement x i = (((List.ofFn x).mergeSort (· ≥ ·)).getD i 0) := by
  first
  | exact _root_.Function.descendingRearrangement_apply
  | solve | apply _root_.Function.descendingRearrangement_apply <;> assumption

#print axioms Function.recovered_1

abbrev IsAbsolutelyPermutationSymmetric := @_root_.Function.IsAbsolutelyPermutationSymmetric

theorem recovered_3
    (f : (Fin n → ℝ) → EReal) :
    IsAbsolutelyPermutationSymmetric f ↔
      (∀ x, f x ≠ ⊥) ∧ {x | f x < ⊤}.Nonempty ∧
        ∀ x : Fin n → ℝ, f x = f (|x|↓) := by
  first
  | exact _root_.Function.isAbsolutelyPermutationSymmetric_iff
  | solve | apply _root_.Function.isAbsolutelyPermutationSymmetric_iff <;> assumption

#print axioms Function.recovered_3

instance : IsAbsolutelyPermutationSymmetric (fun _ : Fin n → ℝ ↦ (0 : EReal)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x
    -- The constant zero function never takes the value `-∞`.
    simp
  · -- The origin lies in the effective domain because `0 < ⊤` in `EReal`.
    refine ⟨0, ?_⟩
    simp
  · intro x
    -- Rearranging the input does not change a constant function.
    simp

end

end

end Function



end Recovery_F_ee17c04fbffd8050d590213a
