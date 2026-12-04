module

public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

variable {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The affine map with value `fy` at the sample point `y` and slope `g`. If `fy = f y` and
`g` is a subgradient there, this map supports `f` from below. -/
def sampledAffineMinorant (y g : E) (fy : ℝ) : E →ᵃ[ℝ] ℝ :=
  AffineMap.const ℝ E (fy - inner ℝ g y) +
    LinearMap.toAffineMap (((innerSL ℝ) g).toLinearMap)

/-- At `x`, the affine map sampled at `y` evaluates to `fy + ⟪g, x - y⟫`. -/
@[simp] theorem sampledAffineMinorant_apply (y g x : E) (fy : ℝ) :
    sampledAffineMinorant y g fy x = fy + inner ℝ g (x - y) := by
  simp [sampledAffineMinorant, sub_eq_add_neg, inner_add_right, inner_neg_right]
  ring
