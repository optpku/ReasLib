module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Order.Filter.Extr
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

universe u v

variable {E₁ : Type u} {E₂ : Type v}
  [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]

/-- The penalized dual maximand
`u ↦ ⟪A x, u⟫ - \hat φ(u) - μ₂ d₂(u)` appearing in the smoothed primal objective. -/
def smoothedPrimalObjectiveMaximand
    (A : E₁ →L[ℝ] StrongDual ℝ E₂) (hatφ d₂ : E₂ → ℝ) (μ₂ : ℝ) (x : E₁) : E₂ → ℝ :=
  fun u ↦ A x u - hatφ u - μ₂ * d₂ u

/-- The smoothed primal objective at `x` is
`hatf x + sSup (smoothedPrimalObjectiveMaximand A hatφ d₂ μ₂ x '' Q₂)`.
In the smoothing setting, `μ₂` is positive and `d₂` is a prox-function on `Q₂`.
Whenever the penalized maximand has a feasible maximizer on `Q₂`, the objective equals
`\hat f(x) + max_{u ∈ Q₂} {⟪A x, u⟫ - \hat φ(u) - μ₂ d₂(u)}`. -/
def smoothedPrimalObjective
    (A : E₁ →L[ℝ] StrongDual ℝ E₂) (Q₂ : Set E₂)
    (hatf : E₁ → ℝ) (hatφ d₂ : E₂ → ℝ) (μ₂ : ℝ) : E₁ → ℝ :=
  fun x ↦ hatf x + sSup (smoothedPrimalObjectiveMaximand A hatφ d₂ μ₂ x '' Q₂)

-- Proof sketch: unfold `smoothedPrimalObjective`; the right-hand side is exactly the defining
-- formula `\hat f(x) + sup_{u ∈ Q₂} (⟪A x, u⟫ - \hat φ(u) - μ₂ d₂(u))`.
/-- Evaluating `smoothedPrimalObjective` recovers the defining sum of `\hat f(x)` and the
supremum of the penalized dual maximand over `Q₂`. -/
@[simp]
theorem smoothedPrimalObjective_apply
    (A : E₁ →L[ℝ] StrongDual ℝ E₂) (Q₂ : Set E₂)
    (hatf : E₁ → ℝ) (hatφ d₂ : E₂ → ℝ) (μ₂ : ℝ) (x : E₁) :
    smoothedPrimalObjective A Q₂ hatf hatφ d₂ μ₂ x =
      hatf x + sSup (smoothedPrimalObjectiveMaximand A hatφ d₂ μ₂ x '' Q₂) :=
  rfl

/-- The argmax set of the penalized dual maximand at `x`, encoding the admissible choices of the
dual optimizer `u_{μ₂}(x)` as feasible maximizers on `Q₂`. -/
abbrev smoothedPrimalObjectiveArgmax
    (A : E₁ →L[ℝ] StrongDual ℝ E₂) (Q₂ : Set E₂) (hatφ d₂ : E₂ → ℝ) (μ₂ : ℝ) :
    E₁ → Set E₂ :=
  fun x ↦ {u | u ∈ Q₂ ∧ IsMaxOn (smoothedPrimalObjectiveMaximand A hatφ d₂ μ₂ x) Q₂ u}

-- Proof sketch: unfold `smoothedPrimalObjectiveArgmax`; membership is definitionally the
-- statement that `u` belongs to `Q₂` and maximizes the penalized dual maximand on `Q₂`.
/-- A point belongs to `smoothedPrimalObjectiveArgmax A Q₂ hatφ d₂ μ₂ x` exactly when it lies in
the feasible argmax set of `u ↦ ⟪A x, u⟫ - \hat φ(u) - μ₂ d₂(u)` over `Q₂`. -/
@[simp]
theorem mem_smoothedPrimalObjectiveArgmax_iff
    (A : E₁ →L[ℝ] StrongDual ℝ E₂) (Q₂ : Set E₂) (hatφ d₂ : E₂ → ℝ) (μ₂ : ℝ)
    (x : E₁) (u : E₂) :
    u ∈ smoothedPrimalObjectiveArgmax A Q₂ hatφ d₂ μ₂ x ↔
      u ∈ Q₂ ∧ IsMaxOn (smoothedPrimalObjectiveMaximand A hatφ d₂ μ₂ x) Q₂ u :=
  Iff.rfl

section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The single-space smoothed primal objective with zero primal offset and linear-plus-quadratic
dual penalty `u ↦ b u + B u u`. The same operator `B` supplies the coupling `B x u` and
the quadratic term `B u u`, and the regularized supremum ranges over `Q`. -/
abbrev primalFormSmoothedObjective
    (B : E →L[ℝ] StrongDual ℝ E) (Q : Set E) (b : StrongDual ℝ E) (d : E → ℝ) (μ : ℝ) :
    E → ℝ :=
  smoothedPrimalObjective B Q 0 (fun u ↦ b u + B u u) d μ

/-- The smoothed objective at `x` is the supremum over `Q` of the coupling `B x u`
minus the grouped dual penalty `b u + B u u` and the regularization term `μ * d u`. -/
@[simp] theorem primalFormSmoothedObjective_def
    (B : E →L[ℝ] StrongDual ℝ E) (Q : Set E) (b : StrongDual ℝ E) (d : E → ℝ) (μ : ℝ) (x : E) :
    primalFormSmoothedObjective B Q b d μ x =
      sSup ((fun u : E ↦ B x u - (b u + B u u) - μ * d u) '' Q) := by
  simpa [primalFormSmoothedObjective, smoothedPrimalObjectiveMaximand] using
    smoothedPrimalObjective_apply B Q (0 : E → ℝ) (fun u : E ↦ b u + B u u) d μ x

/-- The smoothed objective at `x` is the supremum over `Q` of
`B x u - μ * d u - b u - B u u`. This supremum equals the maximum when
a feasible maximizer exists. -/
theorem primalFormSmoothedObjective_apply
    (B : E →L[ℝ] StrongDual ℝ E) (Q : Set E) (b : StrongDual ℝ E) (d : E → ℝ) (μ : ℝ) (x : E) :
    primalFormSmoothedObjective B Q b d μ x =
      sSup ((fun u : E ↦ B x u - μ * d u - b u - B u u) '' Q) := by
  have hmaximand :
      (fun u : E ↦ B x u - (b u + B u u) - μ * d u) =
        fun u : E ↦ B x u - μ * d u - b u - B u u := by
    funext u
    ring_nf
  rw [primalFormSmoothedObjective_def, hmaximand]

end

end
