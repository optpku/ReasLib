import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap08.Definition_8_15
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_1e040fdba3f236f1fbbf4a74



-- Declarations for this item will be appended below by the statement pipeline.

universe u

section

variable {α : Type u} [PseudoMetricSpace α]

/- Definition 8.15 is `source-facing`: the textbook introduces a property of a sequence relative
to a fixed set, namely that the distance to each point of the set does not increase from one
iterate to the next. The natural owner abstraction is therefore a predicate on `x : ℕ → α` and
`S : Set α`, with a companion bridge to the canonical order-theoretic notion `Antitone` applied to
the distance profile `k ↦ dist (x k) y`. -/

/-  Definition 8.15: a sequence `x` is Fejér monotone with respect to `S` if, for every
`y ∈ S`, the distance from `x (k + 1)` to `y` is at most the distance from `x k` to `y` for all
`k ≥ 0`. -/

def recovered_0 (x : ℕ → α) (S : Set α) : Prop :=
  ∀ y ∈ S, ∀ k : ℕ, dist (x (k + 1)) y ≤ dist (x k) y

-- Proof sketch: apply `antitone_nat_of_succ_le` pointwise in `y` to pass from the successor-step
-- inequalities to an antitone distance profile, and recover the displayed successor inequality
-- from antitonicity by evaluating at `k ≤ k + 1`.
/-  The Fejér monotonicity condition is equivalent to saying that, for each `y ∈ S`, the distance
profile `k ↦ dist (x k) y` is antitone. -/

example : @recovered_0 = @_root_.IsFejerMonotoneWithRespectTo := rfl
#print axioms recovered_0

theorem recovered_1
    (x : ℕ → α) (S : Set α) :
    IsFejerMonotoneWithRespectTo x S ↔
      ∀ y ∈ S, Antitone (fun k ↦ dist (x k) y) := by
  first
  | exact _root_.isFejerMonotoneWithRespectTo_iff_antitone_dist
  | solve | apply _root_.isFejerMonotoneWithRespectTo_iff_antitone_dist <;> assumption

#print axioms recovered_1
end



end Recovery_F_1e040fdba3f236f1fbbf4a74
