/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Data.Set.Function
public import Mathlib.Order.Bounds.Defs

/-!
# Stagewise lower bounds for a terminal objective

If the terminal objective agrees with a stage objective on that stage's set,
a lower bound on the stage objective also bounds the terminal objective at
the stage iterate. The result applies in particular when the lower bound is
an attained stage minimum.

## References

* Yurii Nesterov, *Introductory Lectures on Convex Optimization: A Basic Course*,
  Chapter 2.
-/

public section

universe u v

namespace StageBounds

variable {E : Type u} {β : Type v} [Preorder β]
variable (p : ℕ) (𝓛 : ℕ → Set E) (f : ℕ → E → β) (x : ℕ → E) (fStar : ℕ → β)

/-- Suppose that at every stage `k ≤ p` the iterate `x k` belongs to `𝓛 k`, the terminal objective
`f p` agrees with `f k` on `𝓛 k`, and `fStar k` is a lower bound for the values of `f k` on
`𝓛 k`. Then `fStar k ≤ f p (x k)` at each such stage. -/
theorem lower_bound_le_terminal_value
    (hx_mem : ∀ ⦃k : ℕ⦄, k ≤ p → x k ∈ 𝓛 k)
    (hagree : ∀ ⦃k : ℕ⦄, k ≤ p → (𝓛 k).EqOn (f p) (f k))
    (hlower : ∀ ⦃k : ℕ⦄, k ≤ p → fStar k ∈ lowerBounds (f k '' 𝓛 k))
    {k : ℕ} (hk : k ≤ p) :
    f p (x k) ≥ fStar k := by
  -- Feasibility puts the stage objective value in the image to which the bound applies.
  have hstage : fStar k ≤ f k (x k) :=
    hlower hk <| Set.mem_image_of_mem _ (hx_mem hk)
  have hagree_value : f p (x k) = f k (x k) :=
    hagree hk (hx_mem hk)
  simpa [hagree_value] using hstage

/-- Suppose that at every stage `k ≤ p` the iterate `x k` belongs to `𝓛 k`, the terminal objective
`f p` agrees with `f k` on `𝓛 k`, and `fStar k` is the attained minimum of `f k` on `𝓛 k`.
Then `fStar k ≤ f p (x k)` at each such stage. -/
theorem minimum_le_terminal_value
    (hx_mem : ∀ ⦃k : ℕ⦄, k ≤ p → x k ∈ 𝓛 k)
    (hagree : ∀ ⦃k : ℕ⦄, k ≤ p → (𝓛 k).EqOn (f p) (f k))
    (hmin : ∀ ⦃k : ℕ⦄, k ≤ p → IsLeast (f k '' 𝓛 k) (fStar k))
    {k : ℕ} (hk : k ≤ p) :
    f p (x k) ≥ fStar k :=
  lower_bound_le_terminal_value p 𝓛 f x fStar hx_mem hagree
    (fun {_k} hk ↦ (hmin hk).2) hk

end StageBounds
