module
public import Mathlib.Data.Real.Sqrt
public import Mathlib.Analysis.Normed.Group.Basic

@[expose] public section

noncomputable section

/-- The projected-subgradient half-squared-diameter stepsize `√(2 Θ) / (L √(k + 1))`. -/
def projectedSubgradientHalfSquaredDiameterStepsize (Θ L : ℝ) (k : ℕ) : ℝ :=
  Real.sqrt (2 * Θ) / (L * Real.sqrt ((k : ℝ) + 1))

/-- The adaptive projected-subgradient stepsize using the vector norm, with the constant-rule
fallback when the vector is zero. -/
def projectedSubgradientAdaptiveHalfSquaredDiameterStepsize {E : Type*} [NormedAddCommGroup E]
    (Θ L : ℝ) (k : ℕ) (v : E) : ℝ :=
  if ‖v‖ = 0 then
    projectedSubgradientHalfSquaredDiameterStepsize Θ L k
  else
    Real.sqrt (2 * Θ) / (‖v‖ * Real.sqrt ((k : ℝ) + 1))

/-- A sequence uses the constant projected-subgradient half-squared-diameter stepsize rule when
each term equals the named scalar formula. -/
def projectedSubgradientUsesHalfSquaredDiameterStepsize
    (Θ L : ℝ) (t : ℕ → ℝ) : Prop :=
  ∀ k, t k = projectedSubgradientHalfSquaredDiameterStepsize Θ L k

/-- A sequence uses the adaptive projected-subgradient half-squared-diameter stepsize rule when
each term equals the adaptive formula evaluated at its corresponding vector. -/
def projectedSubgradientUsesAdaptiveHalfSquaredDiameterStepsize {E : Type*}
    [NormedAddCommGroup E] (Θ L : ℝ) (v : ℕ → E) (t : ℕ → ℝ) : Prop :=
  ∀ k, t k = projectedSubgradientAdaptiveHalfSquaredDiameterStepsize Θ L k (v k)

@[simp] theorem projectedSubgradientAdaptiveHalfSquaredDiameterStepsize_zero
    {E : Type*} [NormedAddCommGroup E] (Θ L : ℝ) (k : ℕ) :
    projectedSubgradientAdaptiveHalfSquaredDiameterStepsize Θ L k (0 : E) =
      projectedSubgradientHalfSquaredDiameterStepsize Θ L k := by
  simp [projectedSubgradientAdaptiveHalfSquaredDiameterStepsize]

theorem projectedSubgradientAdaptiveHalfSquaredDiameterStepsize_of_ne_zero
    {E : Type*} [NormedAddCommGroup E] {Θ L : ℝ} {k : ℕ} {v : E} (hv : v ≠ 0) :
    projectedSubgradientAdaptiveHalfSquaredDiameterStepsize Θ L k v =
      Real.sqrt (2 * Θ) / (‖v‖ * Real.sqrt ((k : ℝ) + 1)) := by
  have hnorm : ‖v‖ ≠ 0 := by
    simpa [norm_eq_zero] using hv
  simp [projectedSubgradientAdaptiveHalfSquaredDiameterStepsize, hnorm]

theorem projectedSubgradientUsesHalfSquaredDiameterStepsize_apply
    {Θ L : ℝ} {t : ℕ → ℝ}
    (h : projectedSubgradientUsesHalfSquaredDiameterStepsize Θ L t) (k : ℕ) :
    t k = projectedSubgradientHalfSquaredDiameterStepsize Θ L k :=
  h k

theorem projectedSubgradientUsesAdaptiveHalfSquaredDiameterStepsize_apply
    {E : Type*} [NormedAddCommGroup E] {Θ L : ℝ} {v : ℕ → E} {t : ℕ → ℝ}
    (h : projectedSubgradientUsesAdaptiveHalfSquaredDiameterStepsize Θ L v t) (k : ℕ) :
    t k = projectedSubgradientAdaptiveHalfSquaredDiameterStepsize Θ L k (v k) :=
  h k
