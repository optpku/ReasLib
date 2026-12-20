/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Summability under block repetition

Repeating each term of a nonnegative summable real sequence in a block of
fixed positive length preserves summability. Division and remainder by the
block length identify the repeated series with a sum over block indices and
a finite set of positions. Each block sum is the original term multiplied
by the block length.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*, Chapter 13.
-/

public section

namespace ReasLib

/-- Repeating each term of a nonnegative summable real sequence in a block of positive
length `p` gives a summable sequence `k ↦ f (k / p)`. The residue classes modulo `p`
are the finite fibers of the reindexing. -/
lemma summable_block_repeat
    (f : ℕ → ℝ)
    (h_nonneg : ∀ n : ℕ, 0 ≤ f n)
    (p : ℕ)
    (hp : 0 < p)
    (hf : Summable f) :
    Summable (fun k : ℕ ↦ f (k / p)) := by
  let g : ℕ × Fin p → ℝ := fun x ↦ f x.1
  have hprod : Summable g := by
    have hfiber : ∀ n : ℕ, Summable (fun r : Fin p ↦ g (n, r)) := by
      intro n
      -- Each block fiber is a finite constant sum.
      exact (hasSum_fintype (fun r : Fin p ↦ g (n, r))).summable
    have houter : Summable (fun n : ℕ ↦ ∑' r : Fin p, g (n, r)) := by
      -- The outer series is just the finite scalar multiple `p • f n`.
      simpa [g, tsum_fintype, Finset.sum_const, Fintype.card_fin, nsmul_eq_mul, mul_comm] using
        (hf.mul_left (p : ℝ))
    -- Summability on the product follows from the fiberwise criterion for nonnegative series.
    exact (summable_prod_of_nonneg (f := g) (fun x ↦ h_nonneg x.1)).2 ⟨hfiber, houter⟩
  let e : ℕ ≃ ℕ × Fin p := @Nat.divModEquiv p ⟨Nat.ne_of_gt hp⟩
  have hcomp : Summable (fun k : ℕ ↦ g (e k)) := e.summable_iff.mpr hprod
  -- Reindexing by `Nat.divModEquiv` turns the product-series back into `f (k / p)`.
  exact hcomp

end ReasLib
