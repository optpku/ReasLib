import FirstOrderMethodsOptimization_Beck_2017.Chap01.Lemma_1_1
import FirstOrderMethodsOptimization_Beck_2017.Chap10.Lemma_10_61
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Order.Filter.Extr
import ReasLib.Analysis.Normed.StrongDual
import ReasLib.MergeRecovery.PrivateAccess

noncomputable section

universe u

open Metric

section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/- The set `Λ_a` of primal counterparts of a dual vector `a`: the unit-ball points where the
pairing with `a` attains the operator norm. This is equivalent to the source's zero/nonzero
case split, but keeps only the canonical primitive data on the continuous dual. -/
end

-- Chapter 7 owns the public `Λ[...]` notation. Keep this chapter-specific overload private so
-- importing both chapters does not duplicate the generated global parser declaration.
local notation "Λ[" a "]" => primalCounterparts a

section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/- Helper for Lemma 10.61: a maximizer of a real linear functional on the symmetric closed unit
ball controls the absolute value of that functional everywhere on the ball. -/
theorem source0_primalCounterparts_eq_closedBall_of_eq_zero
    {a : E →L[ℝ] ℝ} (ha : a = 0) :
    Λ[a] = closedBall (0 : E) 1 := by
  ext x
  constructor
  · intro hx
    -- When `a = 0`, the owner condition keeps only the closed-ball bound.
    rw [mem_closedBall_zero_iff]
    rw [ha] at hx
    exact hx.1
  · intro hx
    -- Conversely, every point of the closed unit ball satisfies the trivial zero-functional clause.
    rw [primalCounterparts, ha]
    constructor
    · simpa [mem_closedBall_zero_iff] using hx
    · simp

-- Proof sketch: the equality `a a† = ‖a‖` is part of the defining condition of
-- `primalCounterparts a`.
/- Lemma 10.61 (3): every primal counterpart `a† ∈ Λ_a` satisfies
`⟨a, a†⟩ = ‖a‖_*`, written here as `a a† = ‖a‖`. -/
end
