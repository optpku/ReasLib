import ReasLib.Optimization.Proximal.Indicator
noncomputable section
-- The generic bridge does not require convexity, finite dimension or completeness.
example {E : Type*} [NormedAddCommGroup E] (C : Set E) (hC : C.Nonempty) (x : E) :
    prox[extendedIndicator C] x = P[C] x :=
  prox_extendedIndicator_eq_projection_mapping C hC x
-- Finite interval clamps and the infinite ray are two cases of the same interface.
example (x : ℝ) :
    prox[extendedIndicator {y : ℝ | 0 ≤ y ∧ (y : EReal) ≤ ((⊤ : ENNReal) : EReal)}] x =
      {max x 0} := by
  simpa using prox_nonnegative_interval_indicator_eq_singleton ⊤ x
example (eta : ENNReal) (heta : eta ≠ ⊤) (x : ℝ) :
    prox[extendedIndicator {y : ℝ | 0 ≤ y ∧ (y : EReal) ≤ (eta : EReal)}] x =
      {min (max x 0) eta.toReal} := by
  simpa [heta] using prox_nonnegative_interval_indicator_eq_singleton eta x
