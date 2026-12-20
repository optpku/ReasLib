/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.PartialInfimum
public import ReasLib.Analysis.Convex.Subdifferential.AffineSupport
public import ReasLib.Analysis.InnerProductSpace.ProdL2
import all ReasLib.Analysis.InnerProductSpace.ProdL2

/-!
# Subgradients of an attained partial infimum

Let the marginal function of `F` be its infimum over the second variable.
If the infimum at `x` is attained at `(x, y)`, a vector `u` supports the
marginal at `x` exactly when `(u, 0)` supports `F` at `(x, y)` for the
product inner product. The zero second component lets the product support
inequality pass to the infimum over each fiber.

## References

* Heinz H. Bauschke and Patrick L. Combettes, *Convex Analysis and Monotone Operator
  Theory in Hilbert Spaces* (2017), Chapter 16.
-/

public section

open scoped InnerProductSpace

universe u v

namespace ERealFunction

variable {H : Type u} {K : Type v}
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable [NormedAddCommGroup K] [InnerProductSpace ℝ K]

-- Unfold both memberships into affine-minorant inequalities. In the forward direction, bound
-- the marginal at the first coordinate of a pair by the chosen fiber value. In the reverse
-- direction, test the product inequality on every pair in the fiber and take the infimum.
/-- If the marginal of a function `F` with values in `]-∞,+∞]` attains its infimum over the
second variable at `(x, y)`, then `u` is a subgradient of the marginal at `x` if and only if
`(u, 0)` is a subgradient of `F` at `(x, y)` for the `ℓ²` product inner product. -/
theorem mem_subdifferential_marginal_iff_mem_subdifferential_prod
    (F : H × K → Set.Ioi (⊥ : EReal)) (x : H) (y : K)
    (hxy : marginalFunction F x = (F (x, y) : EReal)) (u : H) :
    u ∈ subdifferential (marginalFunction F) x ↔
      (u, (0 : K)) ∈
        @subdifferential (H × K) (L2Prod.normedAddCommGroupToProd H K)
          (L2Prod.innerProductSpaceToProd H K) (Set.Ioi (⊥ : EReal)) inferInstance F (x, y) := by
  rw [mem_subdifferential_iff (marginalFunction F) x u,
    @mem_subdifferential_iff (H × K) (L2Prod.normedAddCommGroupToProd H K)
      (L2Prod.innerProductSpaceToProd H K) (Set.Ioi (⊥ : EReal)) inferInstance F (x, y)
      (u, (0 : K))]
  constructor
  · intro hu p
    rcases p with ⟨x', y'⟩
    have hux :
        (⟪x' - x, u⟫_ℝ : EReal) + marginalFunction F x ≤ marginalFunction F x' :=
      hu x'
    change
      (⟪WithLp.toLp 2 (x' - x, y' - y), WithLp.toLp 2 (u, (0 : K))⟫_ℝ : EReal) +
        (F (x, y) : EReal) ≤ (F (x', y') : EReal)
    simpa only [WithLp.prod_inner_apply, WithLp.toLp_fst, WithLp.toLp_snd, inner_zero_right,
      add_zero, hxy] using hux.trans (marginalFunction_le F x' y')
  · intro hu x'
    change
      (⟪x' - x, u⟫_ℝ : EReal) + marginalFunction F x ≤
        sInf (Set.range fun y' : K ↦ (F (x', y') : EReal))
    refine le_sInf ?_
    rintro _ ⟨y', rfl⟩
    have hxy' := hu (x', y')
    change
      (⟪WithLp.toLp 2 (x' - x, y' - y), WithLp.toLp 2 (u, (0 : K))⟫_ℝ : EReal) +
        (F (x, y) : EReal) ≤ (F (x', y') : EReal) at hxy'
    simpa only [WithLp.prod_inner_apply, WithLp.toLp_fst, WithLp.toLp_snd, inner_zero_right,
      add_zero, hxy] using hxy'

end ERealFunction
