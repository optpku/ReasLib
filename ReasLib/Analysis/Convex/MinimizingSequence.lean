module

public import ReasLib.Analysis.Convex.EffectiveDomain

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

/-- A sequence is minimizing exactly when its values are finite and converge to the infimum of
the function's range. -/
theorem isMinimizingSequence_iff_lt_top (f : X → EReal) (x : ℕ → X) :
    IsMinimizingSequence f x ↔
      (∀ n : ℕ, f (x n) < ⊤) ∧
        Tendsto (f ∘ x) atTop (nhds (sInf (Set.range f))) := by
  simp [IsMinimizingSequence, mem_effective_domain]

end ERealFunction
