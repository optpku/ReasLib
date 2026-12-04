/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Xuanzhi Ren
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@cdaedff51aa8473d10341ae5afb27386db4d11c1:ReasBook/Books/ProbabilityTheory_Klenke_2020/README.md (formalization contributor).
-/

module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Tactic.Linarith

/-!
# Iterated derivatives at a point and on a neighborhood

`HasIteratedDerivNeighborhoodAt` expresses finite-order differentiability at
a real point for a function taking values in a real normed space. The lower
derivatives have to exist throughout a common open interval around the point,
and the derivative at the highest order only has to exist at the point itself.
The condition passes to lower orders and, with the order reduced by one, to
the first derivative.
-/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `HasIteratedDerivNeighborhoodAt f n x` encodes the classical
one-variable meaning that `f` is `n`-times differentiable at `x`: the lower iterated derivatives
exist on an interval around `x`, and the top iterated derivative exists at `x`. -/
@[expose] public def HasIteratedDerivNeighborhoodAt (f : ℝ → E) : ℕ → ℝ → Prop
  | 0, _ => True
  | n + 1, x =>
      ∃ ε > 0,
        (∀ k, k + 1 < n + 1 →
          DifferentiableOn ℝ (iteratedDeriv k f) (Set.Ioo (x - ε) (x + ε))) ∧
        DifferentiableAt ℝ (iteratedDeriv n f) x

namespace HasIteratedDerivNeighborhoodAt

/-- Every derivative order strictly below the top neighborhood order is
genuinely differentiable at the center point. -/
public theorem differentiableAt_iteratedDeriv
    {f : ℝ → E} {n k : ℕ} {x : ℝ}
    (h : HasIteratedDerivNeighborhoodAt f n x) (hk : k < n) :
    DifferentiableAt ℝ (iteratedDeriv k f) x := by
  cases n with
  | zero =>
      exact (Nat.not_lt_zero _ hk).elim
  | succ n =>
      rcases h with ⟨ε, hε, hDiff, hTop⟩
      by_cases hkn : k = n
      · -- Proof comment: at the top available order, differentiability at the center is part of
        -- the neighborhood hypothesis itself.
        simpa [hkn] using hTop
      · -- Proof comment: lower orders are differentiable on a whole interval around the center,
        -- so the pointwise differentiability follows by restricting that open neighborhood.
        have hkn_lt : k < n := lt_of_le_of_ne (Nat.le_of_lt_succ hk) hkn
        have hx :
            x ∈ Set.Ioo (x - ε) (x + ε) := by
          constructor <;> linarith
        exact (hDiff k (Nat.succ_lt_succ hkn_lt) x hx).differentiableAt
          (isOpen_Ioo.mem_nhds hx)

/-- Dropping the first derivative from the hypothesis
preserves the same interval for the remaining derivative chain. -/
public theorem tail
    {f : ℝ → E} {n : ℕ} {x : ℝ}
    (h : HasIteratedDerivNeighborhoodAt f (n + 1) x) :
    HasIteratedDerivNeighborhoodAt (iteratedDeriv 1 f) n x := by
  cases n with
  | zero =>
      trivial
  | succ n =>
      rcases h with ⟨ε, hε, hDiff, hTop⟩
      refine ⟨ε, hε, ?_, ?_⟩
      · -- Proof comment: every lower derivative statement just shifts its index by one.
        intro k hk
        simpa [iteratedDeriv_one, iteratedDeriv_succ'] using
          hDiff (k + 1) (Nat.succ_lt_succ hk)
      · -- Proof comment: the new top differentiability statement is exactly the old one with one
        -- derivative peeled off.
        simpa [iteratedDeriv_one, iteratedDeriv_succ'] using hTop

/-- Neighborhood differentiability holds at every
smaller derivative order. -/
public theorem mono
    {f : ℝ → E} {n k : ℕ} {x : ℝ}
    (h : HasIteratedDerivNeighborhoodAt f n x) (hk : k ≤ n) :
    HasIteratedDerivNeighborhoodAt f k x := by
  induction k generalizing n with
  | zero =>
      trivial
  | succ k ih =>
      cases n with
      | zero =>
          exact (Nat.not_succ_le_zero _ hk).elim
      | succ n =>
          rcases h with ⟨ε, hε, hDiff, hTop⟩
          refine ⟨ε, hε, ?_, ?_⟩
          · -- Proof comment: the lower-order interval differentiability statements are inherited
            -- directly from the longer derivative chain.
            intro j hj
            exact hDiff j (lt_of_lt_of_le hj hk)
          · -- Proof comment: the new top derivative lies strictly below the original top order,
            -- so the previous companion lemma upgrades it to pointwise differentiability.
            exact
              differentiableAt_iteratedDeriv
                (n := n + 1) (k := k) ⟨ε, hε, hDiff, hTop⟩ (Nat.lt_of_succ_le hk)

end HasIteratedDerivNeighborhoodAt
