module

public import ReasLib.Data.Nat.ZeroDelay
public import ReasLib.Optimization.Problems.ADMM.SubgradientGraph

/-!
# Directed lag supply on subgradient graphs

This module compares a point and its subgradient with their zero-extended
values at an earlier time. If the subgradient graph contains the origin,
delaying both histories preserves graph membership even before the first sample.

The lag supply weights the two directions of the comparison. For nonnegative
weights, the two subgradient inequalities bound this supply below by the
difference of the weights times the difference of the normalized graph heights.
-/

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Qiming Dai
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Papers/glowinski_admm_counterexample/README.md (formalization contributor).
-/

@[expose] public section

namespace ADMM.UnitCircle.Supply

/-- Zero extension preserves actual subgradient graph membership. -/
theorem zeroDelay_graph {m : ℕ} {f : (Fin m → ℝ) → EReal}
    {x g : ℕ → Fin m → ℝ} (hzero : IsSubgradientAt f 0 0)
    (hgraph : ∀ k, IsSubgradientAt f (g k) (x k)) (j k : ℕ) :
    IsSubgradientAt f (zeroDelay g j k) (zeroDelay x j k) := by
  by_cases hj : j ≤ k
  · simpa only [zeroDelay, ite_eq_left hj] using hgraph (k - j)
  · simpa only [zeroDelay, ite_eq_right hj] using hzero

/-- The zero-extended graph heights agree with zero extension of the heights. -/
theorem graphValue_zeroDelay {m : ℕ} (f : (Fin m → ℝ) → EReal)
    (x : ℕ → Fin m → ℝ) (j k : ℕ) :
    graphValue f (zeroDelay x j k) = zeroDelay (graphValue f ∘ x) j k := by
  by_cases hj : j ≤ k <;> simp [zeroDelay, hj, graphValue]

/-- The lag supply includes both comparison directions at their common
later time. Reindexing its reverse term yields the forward shift multiplier. -/
noncomputable def lagSupply {m : ℕ} (x g : ℕ → Fin m → ℝ)
    (a b : ℝ) (j k : ℕ) : ℝ :=
  a * dotProduct (g k) (x k - zeroDelay x j k) +
    b * dotProduct (zeroDelay g j k) (zeroDelay x j k - x k)

/-- The convex lower bound is valid also across the initial zero boundary. -/
theorem lagSupply_lower {m : ℕ} {f : (Fin m → ℝ) → EReal}
    {x g : ℕ → Fin m → ℝ} (hzero : IsSubgradientAt f 0 0)
    (hgraph : ∀ k, IsSubgradientAt f (g k) (x k))
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (j k : ℕ) :
    (a - b) * (graphValue f (x k) - zeroDelay (graphValue f ∘ x) j k) ≤
      lagSupply x g a b j k := by
  simpa only [lagSupply, graphValue_zeroDelay] using
    directed_lag_lower (hgraph k) (zeroDelay_graph hzero hgraph j k) ha hb

end ADMM.UnitCircle.Supply
