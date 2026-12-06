/-
Copyright (c) 2026 Terence Tao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Tao
ReasBook module-path adaptation: Chengliang Tan.
-/
module

public import ReasLib.Analysis.Polynomial.SendovInterior
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum

/-!
# Sendov's conjecture for a real interior zero

If `p` has degree `n ≥ 2`, all zeroes in the closed unit disk, and a zero at a real `a` with
`0 < a < 1`, then `p'` has a zero at distance strictly less than `1` from `a`.

The proof is by contradiction.  Suppose not; then every critical point `w` satisfies
`‖w - a‖ ≥ 1`. The theorem `Polynomial.exists_reciprocal_derivative_factorization` expresses
`p'` using reciprocal coordinates `qⱼ = (a - wⱼ)⁻¹` in the closed unit disk, and
`Polynomial.exists_unitDisk_root_factorization` factors `p` over `a` and the other zeroes `zⱼ`.
Writing `x + iy = (∑ⱼ qⱼ)/(n-1)`, the polar identity and the two evaluations of `p'(a)`
give the inequality `(⋆)`.

From `(⋆)` the argument branches on the degree.

* For `n ≥ 5`, AM–GM relaxes `(⋆)` to the raw polar inequality `(1Q)`, the centroid identity and
  the two origin identities give `(origin-exact)`, and `Sendov.Classical.polar_origin_incompatible` says
  the two cannot hold together.
* For `n ≤ 5`, `Sendov.Classical.low_degree_contradiction` shows `(⋆)` is already contradictory on its own,
  with no recourse to the origin channel.  The two branches overlap at degree five.

The zero `a = 0` is excluded above (the polar identity divides by `a`) but needs none of this
machinery: `p'(a)` two ways already says `(∏ⱼ qⱼ)(∏ⱼ (a - zⱼ)) = n`, and at `a = 0` both factors
have norm at most one.

## Main statements

* `Polynomial.sendov_interior`: the conjecture for a real zero `0 < a < 1`, every degree `n ≥ 2`;
* `Polynomial.sendov_center`: the conjecture at `a = 0`;
* `Polynomial.sendov_interior_real`: the two combined, `0 ≤ a < 1`.
-/

open Polynomial

/- sendov | Sendov.Classical.Interior | HigherDerivativeSendov_2026.Sendov.Classical.Interior -/
#check (_root_.Polynomial.sendov_interior :
  ∀ {n : ℕ}, 2 ≤ n → ∀ {p : ℂ[X]}, p.natDegree = n →
    (∀ w ∈ p.roots, ‖w‖ ≤ 1) → ∀ {a : ℝ}, 0 < a → a < 1 → p.eval (a : ℂ) = 0 →
    ∃ ζ : ℂ, (derivative p).eval ζ = 0 ∧ ‖ζ - (a : ℂ)‖ < 1)

#check (_root_.Polynomial.sendov_center :
  ∀ {n : ℕ}, 2 ≤ n → ∀ {p : ℂ[X]}, p.natDegree = n →
    (∀ w ∈ p.roots, ‖w‖ ≤ 1) → p.eval 0 = 0 →
    ∃ ζ : ℂ, (derivative p).eval ζ = 0 ∧ ‖ζ‖ < 1)

#check (_root_.Polynomial.sendov_interior_real :
  ∀ {n : ℕ}, 2 ≤ n → ∀ {p : ℂ[X]}, p.natDegree = n →
    (∀ w ∈ p.roots, ‖w‖ ≤ 1) → ∀ {a : ℝ}, 0 ≤ a → a < 1 → p.eval (a : ℂ) = 0 →
    ∃ ζ : ℂ, (derivative p).eval ζ = 0 ∧ ‖ζ - (a : ℂ)‖ < 1)
