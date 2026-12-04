module

public import ReasLib.Analysis.Convex.Subdifferential.Inequality

@[expose] public section

namespace ERealFunction

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- A slope `p` is a supergradient of `g` at `x` if `g z ≤ g x + p (z - x)` for every `z`. -/
def IsSupergradientAt (g : E → EReal) (x : E) (p : Module.Dual ℝ E) : Prop :=
  ∀ z, g z ≤ g x + (p (z - x) : EReal)

/-- The superdifferential of `g` at `x` is the set of its upper supporting slopes at `x`. -/
def superdifferentialAt (g : E → EReal) (x : E) : Set (Module.Dual ℝ E) :=
  {p | IsSupergradientAt g x p}

/-- A slope supports `g` from above at `x` exactly when its negative supports `-g` from below there. -/
theorem mem_superdifferentialAt_iff_neg_mem_subgradientInequalitySet
    {g : E → EReal} {x : E} {p : Module.Dual ℝ E} :
    p ∈ superdifferentialAt g x ↔ -p ∈ subgradientInequalitySet (fun z => -g z) x := by
  change (∀ z, g z ≤ g x + (p (z - x) : EReal)) ↔
    (∀ z, -g x + ((-p) (z - x) : EReal) ≤ -g z)
  have hneg (z : E) : -(g x + (p (z - x) : EReal)) =
      -g x + ((-p) (z - x) : EReal) := by
    rw [EReal.neg_add (Or.inr (EReal.coe_ne_top _)) (Or.inr (EReal.coe_ne_bot _))]
    simp only [LinearMap.neg_apply, EReal.coe_neg, sub_eq_add_neg]
  simp_rw [← hneg, EReal.neg_le_neg_iff]

end ERealFunction
