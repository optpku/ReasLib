/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Proximal.Envelope
public import ReasLib.Optimization.Proximal.Indicator

/-!
# Moreau envelope of a convex set indicator

For a nonempty closed convex set in a complete real inner product space,
the metric projection minimizes the indicator plus the quadratic penalty.
Since the indicator vanishes there, its Moreau envelope at `x` is the
squared distance from `x` to the set divided by `2 μ`, where `μ > 0`
is the envelope parameter.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapter 6.
-/

@[expose] public section

universe u

noncomputable section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable (C : Set E)

/-- For a nonempty closed convex set `C` in a complete real inner-product space, the Moreau
envelope of `δ_ C` at `x` is the indicator value at the metric projection plus the quadratic
penalty `(1 / (2 * μ)) ‖x - P_C x‖²`. -/
theorem moreau_envelope_extendedIndicator_eq_indicator_add_sq_dist
    (hC_nonempty : C.Nonempty) (hC_closed : IsClosed C) (hC_convex : Convex ℝ C)
    (μ : PosReal) (x : E) :
    M[μ, δ_ C] x =
      (δ_ C) (projectionPoint C hC_nonempty hC_closed hC_convex x) +
        ((((1 / (2 * μ) : ℝ) * ‖x - projectionPoint C hC_nonempty hC_closed hC_convex x‖ ^
          (2 : ℕ)) : ℝ) : EReal) := by
  simpa using
    (moreau_envelope_eq_of_scaled_prox_eq_singleton
      (prox_scaledExtendedIndicator_eq_singleton_metricProjection
        C hC_nonempty hC_closed hC_convex μ x))

/-- For a nonempty closed convex set `C` in a complete real inner-product space and a positive
parameter `μ`, the Moreau envelope of `δ_ C` is `(1 / (2 * μ))` times the squared distance to `C`,
viewed as an extended-real-valued function. -/
theorem moreau_envelope_extendedIndicator_eq_half_sq_infDist
    (hC_nonempty : C.Nonempty) (hC_closed : IsClosed C) (hC_convex : Convex ℝ C)
    (μ : PosReal) :
    M[μ, δ_ C] =
      fun x ↦ ((((1 / (2 * μ) : ℝ) * (Metric.infDist x C) ^ (2 : ℕ)) : ℝ) : EReal) := by
  funext x
  calc
    M[μ, δ_ C] x =
        (δ_ C) (projectionPoint C hC_nonempty hC_closed hC_convex x) +
          ((((1 / (2 * μ) : ℝ) *
            ‖x - projectionPoint C hC_nonempty hC_closed hC_convex x‖ ^ (2 : ℕ)) : ℝ) : EReal) := by
          simpa using
            moreau_envelope_extendedIndicator_eq_indicator_add_sq_dist
              C hC_nonempty hC_closed hC_convex μ x
    _ = ((((1 / (2 * μ) : ℝ) *
          ‖x - projectionPoint C hC_nonempty hC_closed hC_convex x‖ ^ (2 : ℕ)) : ℝ) : EReal) := by
          have hP : projectionPoint C hC_nonempty hC_closed hC_convex x ∈ C :=
            projectionPoint_mem C hC_nonempty hC_closed hC_convex x
          simp [extendedIndicator, hP]
    _ = ((((1 / (2 * μ) : ℝ) * (Metric.infDist x C) ^ (2 : ℕ)) : ℝ) : EReal) := by
          simp only [← dist_eq_norm,
            ← infDist_eq_dist_metricProjection C hC_nonempty hC_closed hC_convex x]
