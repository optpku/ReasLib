/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
-/

module

public import Mathlib.Data.PNat.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Probability.Process.HittingTime

/-!
# Positive-time visits and irreducibility

The iterated entrance times of a discrete path enumerate its visits to a state
starting at time one, with value `⊤` when the requested visit never occurs.
The ever-hit probability from `x` to `y` is the probability under `P x` of at
least one positive-time visit to `y`. Irreducibility requires this probability
to be positive for every ordered pair and implies weak irreducibility, which
requires positivity in at least one direction for each pair.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 17.
-/

public section

open MeasureTheory

noncomputable section

universe u v

namespace ProbabilityTheory

variable {Ω : Type u} {E : Type v}

/-- The positive entrance-time family `k ↦ τ_x^k` of the path `X` into the state `x`. The first
entrance time `τ_x^1` is the singleton hitting time `hittingAfter X ({x} : Set E) 1`, and each
successor stage is the next visit to `x` after the previous entrance time. -/
@[expose]
def iteratedEntranceTime (X : ℕ → Ω → E) (x : E) : ℕ+ → Ω → ℕ∞ :=
  fun k ↦
    PNat.recOn k
      (hittingAfter X ({x} : Set E) 1)
      (fun _ τ ω ↦
        sInf ((fun n : ℕ ↦ (n : ℕ∞)) '' {n : ℕ | τ ω < n ∧ X n ω = x}))

-- Proof sketch: specialize `hittingAfter_eq_top_iff` to the singleton `{x}` and negate.
/-- The positive-time entrance time into `x` is finite exactly when the path hits `x` at some
strictly positive time. -/
theorem hittingAfter_singleton_lt_top_iff (X : ℕ → Ω → E) (x : E) (ω : Ω) :
    hittingAfter X ({x} : Set E) 1 ω < ⊤ ↔ ∃ n : ℕ, 0 < n ∧ X n ω = x := by
  constructor
  · intro h
    by_contra hhit
    have htop : hittingAfter X ({x} : Set E) 1 ω = ⊤ := by
      refine (hittingAfter_eq_top_iff).2 ?_
      intro j hj hjx
      exact hhit ⟨j, by omega, by simpa [Set.mem_singleton_iff] using hjx⟩
    simp [htop] at h
  · rintro ⟨n, hn, hnx⟩
    have hle : hittingAfter X ({x} : Set E) 1 ω ≤ n := by
      refine hittingAfter_le_of_mem (i := n) ?_ ?_
      · exact hn
      · simpa [Set.mem_singleton_iff] using hnx
    exact lt_of_le_of_lt hle (by simp)

-- Proof sketch: unfold `iteratedEntranceTime` at `1`; the base case is defined to be the first
-- entrance time.
/-- The first member `τ_x^1` of the entrance-time family is the singleton hitting time
`hittingAfter X ({x} : Set E) 1`. -/
theorem iteratedEntranceTime_one (X : ℕ → Ω → E) (x : E) :
    iteratedEntranceTime X x 1 = hittingAfter X ({x} : Set E) 1 := by
  unfold iteratedEntranceTime
  exact PNat.recOn_one (p := fun _ : ℕ+ => Ω → ℕ∞) _ _

-- Proof sketch: unfold the recursive definition at `k + 1`; the next entrance time is the
-- infimum of all visits to `x` strictly after the previous entrance time.
/-- The successor step of the entrance-time recursion takes the next visit to `x` after the
previous entrance time. -/
theorem iteratedEntranceTime_succ (X : ℕ → Ω → E) (x : E) (k : ℕ+) (ω : Ω) :
    iteratedEntranceTime X x (k + 1) ω =
      sInf ((fun n : ℕ ↦ (n : ℕ∞)) '' {n : ℕ | iteratedEntranceTime X x k ω < n ∧ X n ω = x}) := by
  unfold iteratedEntranceTime
  exact congrFun
    (PNat.recOn_succ k (p := fun _ : ℕ+ => Ω → ℕ∞)
      (hittingAfter X ({x} : Set E) 1)
      (fun _ τ ω ↦
        sInf ((fun n : ℕ ↦ (n : ℕ∞)) '' {n : ℕ | τ ω < n ∧ X n ω = x}))) ω

section

variable [MeasurableSpace Ω]

/-- The probability under the law `P x` that the path `X` ever visits `y` after time `0`. -/
@[expose]
def everHitsProbability (P : E → ProbabilityMeasure Ω) (X : ℕ → Ω → E) (x y : E) : ℝ :=
  (P x : Measure Ω).real {ω | iteratedEntranceTime X y 1 ω < ⊤}

-- Proof sketch: unfold `everHitsProbability` and rewrite the finiteness of the singleton hitting
-- time using `hittingAfter_singleton_lt_top_iff`.
/-- The ever-hit probability is the probability of the positive-time hitting event
`{ω | ∃ n > 0, X n ω = y}` under `P x`. -/
theorem everHitsProbability_def (P : E → ProbabilityMeasure Ω) (X : ℕ → Ω → E) (x y : E) :
    everHitsProbability P X x y = (P x : Measure Ω).real {ω | ∃ n : ℕ, 0 < n ∧ X n ω = y} := by
  unfold everHitsProbability
  rw [iteratedEntranceTime_one]
  exact congrArg (P x : Measure Ω).real (Set.ext (hittingAfter_singleton_lt_top_iff X y))

/-- A discrete-time Markov chain is irreducible if, under the starting law `P x`,
the probability of visiting `y` at a strictly positive time is positive for every pair `x, y`. -/
@[expose]
def IsIrreducibleMarkovChain {Ω : Type u} [MeasurableSpace Ω] {E : Type v}
    (P : E → ProbabilityMeasure Ω) (X : ℕ → Ω → E) : Prop :=
  ∀ x y : E, 0 < everHitsProbability P X x y

/-- A discrete Markov chain is weakly irreducible if for every pair of states at least one of the
two directed ever-hit probabilities is strictly positive. -/
@[expose]
def IsWeaklyIrreducibleMarkovChain {Ω : Type u} [MeasurableSpace Ω] {E : Type v}
    (P : E → ProbabilityMeasure Ω) (X : ℕ → Ω → E) : Prop :=
  ∀ x y : E, 0 < everHitsProbability P X x y + everHitsProbability P X y x

-- Proof sketch: if every directed ever-hit probability is positive, then for each pair `(x, y)`
-- the sum `F(x,y) + F(y,x)` is positive as well.
/-- Every irreducible Markov chain is weakly irreducible. -/
theorem IsIrreducibleMarkovChain.weaklyIrreducible
    {Ω : Type u} [MeasurableSpace Ω] {E : Type v}
    (P : E → ProbabilityMeasure Ω) (X : ℕ → Ω → E)
    (h : IsIrreducibleMarkovChain P X) :
    IsWeaklyIrreducibleMarkovChain P X := by
  intro x y
  -- Proof comment: the first summand is already strictly positive, and the second summand is a
  -- nonnegative probability.
  exact add_pos_of_pos_of_nonneg (h x y) MeasureTheory.measureReal_nonneg

end

end ProbabilityTheory
