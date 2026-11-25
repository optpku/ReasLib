module

public import ReasLib.Analysis.Convex.NormalCone.Inward
public import ReasLib.Analysis.Convex.EffectiveDomain

public section

universe u

variable {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- The vector `-g` belongs to the inward normal cone at `x0` to the finite-value sublevel
set at height `f x0` exactly when the inner product of `g` with the reverse displacement
`x0 - x` is nonnegative at every finite-value point `x` with `f x ≤ f x0`. -/
theorem neg_mem_inwardNormalCone_sublevel_iff {f : V → EReal} {x0 g : V} :
    (-g) ∈ inwardNormalCone {x | x ∈ finite_domain f ∧ f x ≤ f x0} x0 ↔
      ∀ ⦃x : V⦄, x ∈ finite_domain f → f x ≤ f x0 → 0 ≤ inner ℝ g (x0 - x) := by
  rw [neg_mem_inwardNormalCone_iff]
  constructor
  · intro hg x hx hxlevel
    exact hg x ⟨hx, hxlevel⟩
  · intro hg x hx
    exact hg hx.1 hx.2
