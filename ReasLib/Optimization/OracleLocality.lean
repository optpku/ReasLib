module

universe u v w

variable {Problem : Type u} {Query : Type v} {Answer : Type w}

namespace OptimizationOracle

/-- A local optimization oracle has the same answer at `x` for any two problem instances whose
data agree near `x`; the relation `sameDataNear` abstracts the condition that their difference is
supported sufficiently far from the query point. -/
@[expose] public def IsLocal
    (oracle : Problem → Query → Answer)
    (sameDataNear : Problem → Problem → Query → Prop) : Prop :=
  ∀ ⦃problem₁ problem₂ x⦄,
    sameDataNear problem₁ problem₂ x → oracle problem₁ x = oracle problem₂ x

end OptimizationOracle
