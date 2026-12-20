/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.LogSumExp
public import ReasLib.Analysis.Convex.Perspective
public import ReasLib.Analysis.Convex.WithTopFunction

/-!
# The positive-scale log-sum-exp epigraph

The perspective of finite-family log-sum-exp sends a vector `x` and a positive
scale `τ` to `τ * logSumExp (τ⁻¹ • x)`. This module defines the set of triples
`(x, t, τ)` for which this value is at most `t` and gives the corresponding
membership formula.

## References

* Yurii Nesterov, *Introductory Lectures on Convex Optimization: A Basic Course*, Section 5.4.7.
-/

@[expose] public section

noncomputable section

universe v

variable {ι : Type v} [Fintype ι]

/-- The positive-scale perspective epigraph of finite-family log-sum-exp consists of triples
`(x, t, τ)` with `τ > 0` and `τ * logSumExp (τ⁻¹ • x) ≤ t`. It is the constrained epigraph
of the perspective transform, pulled back along `(x, t, τ) ↦ ((τ, x), t)`. -/
def logSumExpEpigraphCone : Set (EuclideanSpace ℝ ι × ℝ × ℝ) :=
  (fun p : EuclideanSpace ℝ ι × ℝ × ℝ ↦ ((p.2.2, p.1), p.2.1)) ⁻¹'
    constrainedEpigraph
      (Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set (EuclideanSpace ℝ ι)))
      (fun z : ℝ × EuclideanSpace ℝ ι ↦ (perspectiveTransform logSumExp z : WithTop ℝ))

/-- A triple `(x, t, τ)` lies in `logSumExpEpigraphCone` exactly when `τ > 0` and
`τ * logSumExp (τ⁻¹ • x) ≤ t`. -/
theorem mem_logSumExpEpigraphCone_iff (x : EuclideanSpace ℝ ι) (t τ : ℝ) :
    (x, t, τ) ∈ logSumExpEpigraphCone ↔
      0 < τ ∧ τ * logSumExp (τ⁻¹ • x) ≤ t := by
  rw [logSumExpEpigraphCone, Set.mem_preimage, mem_constrainedEpigraph_iff]
  simp only [Set.mem_prod, Set.mem_Ioi, Set.mem_univ, and_true]
  constructor
  · rintro ⟨hτ, ht⟩
    refine ⟨hτ, ?_⟩
    rw [perspectiveTransform_apply_of_pos logSumExp (z := (τ, x)) hτ, WithTop.coe_le_coe] at ht
    exact ht
  · rintro ⟨hτ, ht⟩
    refine ⟨hτ, ?_⟩
    rw [perspectiveTransform_apply_of_pos logSumExp (z := (τ, x)) hτ, WithTop.coe_le_coe]
    exact ht
