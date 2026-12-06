/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, ReasBook, Yifan Bai, Wanli Ma, Zichen Wang
-/

module

public import ReasLib.Analysis.Distribution.BoundedVariation.Embedding
public import ReasLib.MeasureTheory.Function.LpBidual

/-!
# Weak compactness at the critical BV Sobolev exponent

On a finite-measure Euclidean domain in dimension greater than one, the canonical
weak-to-weak-star bidual map of critical `Lp` has closed range. This gives weak
compactness of the closure of each zero-centered norm closed ball.
-/

public section

open scoped ENNReal

namespace VariationalRegularization.BVCompactness

variable {d : ℕ} {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
  [MeasureTheory.IsFiniteMeasure (domainMeasure Ω)]

/-- Pulling back the weak image of a zero-centered norm closed ball in critical `Lp`
along the injective weak-space map recovers the same norm-bounded set. -/
lemma isBounded_preimage_criticalLp_closedBall (h1d : 1 < d) (C : ℝ) :
    Bornology.IsBounded
      ((toWeakSpace ℝ (criticalLpSpace Ω (Nat.le_of_lt h1d))) ⁻¹'
        (toWeakSpace ℝ (criticalLpSpace Ω (Nat.le_of_lt h1d)) ''
          Metric.closedBall (0 : criticalLpSpace Ω (Nat.le_of_lt h1d)) C)) := by
  rw [Set.preimage_image_eq _ (toWeakSpace ℝ (criticalLpSpace Ω (Nat.le_of_lt h1d))).injective]
  exact Metric.isBounded_closedBall

/-- A zero-centered norm closed ball in critical `Lp` is weakly closed because the
norm and weak closures of a convex set agree. -/
lemma isClosed_weakImage_criticalLp_closedBall (h1d : 1 < d) (C : ℝ) :
    IsClosed
      (toWeakSpace ℝ (criticalLpSpace Ω (Nat.le_of_lt h1d)) ''
        Metric.closedBall (0 : criticalLpSpace Ω (Nat.le_of_lt h1d)) C) := by
  have hconvex := convex_closedBall (0 : criticalLpSpace Ω (Nat.le_of_lt h1d)) C
  apply isClosed_of_closure_subset
  rw [← hconvex.toWeakSpace_closure ℝ, Metric.isClosed_closedBall.closure_eq]

/-- On a finite-measure domain in dimension greater than one, the canonical map
from weak critical `Lp` into its weak-star bidual has closed range. -/
lemma isClosed_range_criticalLp_bidual (h1d : 1 < d) :
    IsClosed (Set.range (NormedSpace.inclusionInDoubleDualWeak ℝ
      (criticalLpSpace Ω (Nat.le_of_lt h1d)))) := by
  have hreal := (criticalExponent_toReal_holderConjugate h1d).symm
  have hp : criticalExponent d ≠ ⊤ := by
    intro h
    have hpos := hreal.pos
    simp only [h, ENNReal.toReal_top, lt_self_iff_false] at hpos
  have hq : (d : ENNReal) ≠ ⊤ := by simp
  exact @MeasureTheory.Lp.isClosed_range_inclusionInDoubleDualWeak _ _ (domainMeasure Ω)
    inferInstance (criticalExponent d) (d : ENNReal)
    (factOneLeCriticalExponent (Nat.le_of_lt h1d)) ⟨by exact_mod_cast h1d.le⟩
    (criticalExponent_holderConjugate h1d) hp hq hreal

/-- The weak-star closure of the canonical bidual image of any subset of weak
critical `Lp` lies in the range of the bidual map. -/
lemma closure_criticalLp_bidual_image_subset_range (h1d : 1 < d)
    (S : Set (WeakSpace ℝ (criticalLpSpace Ω (Nat.le_of_lt h1d)))) :
    closure
        (NormedSpace.inclusionInDoubleDualWeak ℝ (criticalLpSpace Ω (Nat.le_of_lt h1d)) '' S) ⊆
      Set.range (NormedSpace.inclusionInDoubleDualWeak ℝ (criticalLpSpace Ω (Nat.le_of_lt h1d))) := by
  exact closure_minimal (Set.image_subset_range _ _) (isClosed_range_criticalLp_bidual h1d)

/-- On a finite-measure domain in dimension greater than one, the weak closure of
every zero-centered norm closed ball in critical `Lp` is compact. -/
lemma isCompact_closure_weakImage_criticalLp_closedBall (h1d : 1 < d) (C : ℝ) :
    IsCompact (closure
      (toWeakSpace ℝ (criticalLpSpace Ω (Nat.le_of_lt h1d)) ''
        Metric.closedBall (0 : criticalLpSpace Ω (Nat.le_of_lt h1d)) C)) := by
  exact NormedSpace.isCompact_closure_of_isBounded
    (𝕜 := ℝ) (X := criticalLpSpace Ω (Nat.le_of_lt h1d)) _
    (isBounded_preimage_criticalLp_closedBall (Ω := Ω) h1d C)
    (closure_criticalLp_bidual_image_subset_range h1d _)

end VariationalRegularization.BVCompactness
