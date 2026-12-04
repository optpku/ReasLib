/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
-/

module

public import Mathlib.Topology.Bornology.Basic
public import ReasLib.Analysis.Convex.EffectiveDomain

/-!
# Minimizing sequences for extended-real functions

A minimizing sequence stays in the effective domain and its function values
converge to the infimum of the range. If a real sublevel set at a threshold
strictly above this infimum is bounded, the sequence has bounded range because
its tail lies in the sublevel set and its initial segment is finite.

For a closed proper convex function on a real coordinate space, a trivial recession
cone implies boundedness of sequences whose values approach the infimum, and every
cluster point is a minimizer. When the minimizer is unique, the sequence converges
to it.

## References

* Heinz H. Bauschke and Patrick L. Combettes, *Convex Analysis and Monotone Operator Theory
  in Hilbert Spaces*, Chapters 1 and 11, for the definition and the bounded-sublevel argument.
-/

@[expose] public section

open Filter

universe u

namespace ERealFunction

variable {X : Type u}

/-- A sequence minimizes an extended-real-valued function when it stays in the effective domain
and its function values converge to the infimum of the function's range. -/
def IsMinimizingSequence (f : X → EReal) (x : ℕ → X) : Prop :=
  (∀ n : ℕ, x n ∈ effective_domain f) ∧
    Tendsto (f ∘ x) atTop (nhds (sInf (Set.range f)))

/-- Every term of a minimizing sequence belongs to the function's effective domain. -/
theorem IsMinimizingSequence.mem_dom {f : X → EReal} {x : ℕ → X}
    (hx : IsMinimizingSequence f x) (n : ℕ) :
    x n ∈ effective_domain f :=
  hx.1 n

/-- Every value along a minimizing sequence is strictly below positive infinity. -/
theorem IsMinimizingSequence.lt_top {f : X → EReal} {x : ℕ → X}
    (hx : IsMinimizingSequence f x) (n : ℕ) :
    f (x n) < ⊤ := by
  simpa [mem_effective_domain] using hx.mem_dom n

/-- The values of a minimizing sequence converge to the infimum of the function's range. -/
theorem IsMinimizingSequence.tendsto {f : X → EReal} {x : ℕ → X}
    (hx : IsMinimizingSequence f x) :
    Tendsto (f ∘ x) atTop (nhds (sInf (Set.range f))) :=
  hx.2

/-- A sequence is minimizing exactly when its values are strictly below `+∞` and converge to the
infimum of the function's range. Values equal to `−∞` are allowed. -/
theorem isMinimizingSequence_iff_lt_top (f : X → EReal) (x : ℕ → X) :
    IsMinimizingSequence f x ↔
      (∀ n : ℕ, f (x n) < ⊤) ∧
        Tendsto (f ∘ x) atTop (nhds (sInf (Set.range f))) := by
  simp [IsMinimizingSequence, mem_effective_domain]

/-- A minimizing sequence has bounded range if the real sublevel set at some threshold strictly
above the infimum of the function's range is bounded. The sequence is eventually in that
sublevel set, and its finite initial segment is bounded. -/
theorem IsMinimizingSequence.isBounded_range_of_bounded_realSublevelSet [Bornology X]
    {f : X → EReal} {x : ℕ → X} (hx : IsMinimizingSequence f x) {ξ : ℝ}
    (hξ : sInf (Set.range f) < (ξ : EReal))
    (hbounded : Bornology.IsBounded (realSublevelSet f ξ)) :
    Bornology.IsBounded (Set.range x) := by
  have htail : ∀ᶠ n in atTop, x n ∈ realSublevelSet f ξ := by
    have hle : ∀ᶠ n in atTop, f (x n) ≤ (ξ : EReal) :=
      hx.tendsto.eventually (Iic_mem_nhds hξ)
    simpa only [mem_realSublevelSet] using hle
  rcases eventually_atTop.mp htail with ⟨N, hN⟩
  let s₀ : Set X := x '' {n : ℕ | n < N}
  have hs₀_finite : s₀.Finite := (Set.finite_lt_nat N).image x
  have hrange_subset : Set.range x ⊆ s₀ ∪ realSublevelSet f ξ := by
    rintro y ⟨n, rfl⟩
    by_cases hn : n < N
    · exact Or.inl ⟨n, hn, rfl⟩
    · exact Or.inr (hN n (Nat.le_of_not_lt hn))
  exact (hs₀_finite.isBounded.union hbounded).subset hrange_subset

end ERealFunction
